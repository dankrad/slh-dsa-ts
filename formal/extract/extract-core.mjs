#!/usr/bin/env node
/**
 * Fail-closed TypeScript-to-Lean4 extractor for the CoreTS subset.
 * Parses src/params.ts and src/core.ts via the official TypeScript compiler API
 * and emits formal/Generated/Params.lean and formal/Generated/Core.lean.
 */
import fs from 'node:fs';
import path from 'node:path';
import { createRequire } from 'node:module';
import { fileURLToPath } from 'node:url';

const root = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '../..');
const require = createRequire(import.meta.url);
const ts = require('typescript');

const fail = (msg) => { throw new Error('CoreTS extraction rejected: ' + msg); };
const assert = (cond, msg) => { if (!cond) fail(msg); };

const FORBIDDEN_SHADOWS = new Set([
  'BigInt', 'Number', 'Math', 'Uint8Array', 'Object', 'Array',
  'concat', 'zeroBytes', 'sliceBytes', 'bytesFromNumbers', 'concatNums',
]);

function bindingNames(name) {
  if (!name) return [];
  if (ts.isIdentifier(name)) return [name.text];
  if (ts.isObjectBindingPattern(name) || ts.isArrayBindingPattern(name)) {
    return name.elements.flatMap((e) => (ts.isBindingElement(e) ? bindingNames(e.name) : []));
  }
  fail('unsupported binding pattern kind ' + ts.SyntaxKind[name.kind]);
}

function checkNoShadowing(sf) {
  function visit(node) {
    if (
      ts.isVariableDeclaration(node) || ts.isParameter(node) || ts.isBindingElement(node) ||
      ts.isFunctionDeclaration(node) || ts.isFunctionExpression(node) ||
      ts.isClassDeclaration(node) || ts.isClassExpression(node) ||
      ts.isEnumDeclaration(node) || ts.isModuleDeclaration(node)
    ) {
      for (const n of bindingNames(node.name)) {
        assert(!FORBIDDEN_SHADOWS.has(n), 'binding shadows reserved identifier ' + n);
      }
    }
    if (ts.isClassDeclaration(node) || ts.isClassExpression(node)) fail('classes are unsupported in CoreTS');
    if (ts.isTryStatement(node) || ts.isThrowStatement(node)) {
      if (!sf.fileName.endsWith('params.ts')) fail('exceptions are unsupported in src/core.ts');
    }
    if (node.kind === ts.SyntaxKind.ThisKeyword) fail('this keyword is unsupported in CoreTS');
    ts.forEachChild(node, visit);
  }
  visit(sf);
}

function parseSource(relPath, sourceText) {
  const sf = ts.createSourceFile(relPath, sourceText, ts.ScriptTarget.ES2022, true, ts.ScriptKind.TS);
  assert(sf.parseDiagnostics.length === 0, 'TypeScript parse diagnostics in ' + relPath);
  checkNoShadowing(sf);
  return sf;
}

const PARAM_FIELDS = {
  name: 'string', family: 'family', n: 'number', h: 'number', d: 'number', hp: 'number',
  a: 'number', k: 'number', lgw: 'number', w: 'number', m: 'number',
  len1: 'number', len2: 'number', len: 'number',
  mdBytes: 'number', treeBytes: 'number', leafBytes: 'number',
  forsSignatureBytes: 'number', xmssSignatureBytes: 'number', signatureBytes: 'number',
  publicKeyBytes: 'number', secretKeyBytes: 'number',
};

const ADRS_FIELDS = {
  layer: 'number', tree: 'bigint', typ: 'number', keypair: 'number', word2: 'number', word3: 'number',
};

const KEYPAIR_FIELDS = { secretKey: 'bytes', publicKey: 'bytes' };
const U64STATE_FIELDS = { hi: 'nums', lo: 'nums' };
const U64LIMBS_FIELDS = { l3: 'nums', l2: 'nums', l1: 'nums', l0: 'nums' };

function parseTypeNode(node) {
  assert(node, 'missing type annotation');
  if (node.kind === ts.SyntaxKind.NumberKeyword) return 'number';
  if (node.kind === ts.SyntaxKind.BigIntKeyword) return 'bigint';
  if (node.kind === ts.SyntaxKind.BooleanKeyword) return 'boolean';
  if (node.kind === ts.SyntaxKind.StringKeyword) return 'string';
  if (ts.isTypeOperatorNode(node) && node.operator === ts.SyntaxKind.ReadonlyKeyword) {
    return parseTypeNode(node.type);
  }
  if (ts.isArrayTypeNode(node)) {
    const elem = parseTypeNode(node.elementType);
    if (elem === 'number') return 'nums';
    if (elem === 'bytes') return 'bytesArr';
    fail('unsupported array element type ' + elem);
  }
  if (ts.isUnionTypeNode(node)) {
    const parts = node.types.map((t) =>
      t.kind === ts.SyntaxKind.NullKeyword || (ts.isLiteralTypeNode(t) && t.literal.kind === ts.SyntaxKind.NullKeyword)
        ? 'null'
        : parseTypeNode(t)
    );
    if (parts.length === 2 && parts.includes('bytes') && parts.includes('null')) return 'bytesOrNull';
    fail('unsupported union type: ' + parts.join(' | '));
  }
  if (ts.isTypeReferenceNode(node) && ts.isIdentifier(node.typeName)) {
    const name = node.typeName.text;
    if (name === 'Uint8Array') return 'bytes';
    if (name === 'Parameters') return 'Parameters';
    if (name === 'Primitives') return 'Primitives';
    if (name === 'Adrs') return 'Adrs';
    if (name === 'CoreKeyPair') return 'CoreKeyPair';
    if (name === 'U64State') return 'U64State';
    if (name === 'U64Limbs') return 'U64Limbs';
    if (name === 'HashFamily') return 'family';
    if (name === 'ParameterName') return 'string';
    fail('unsupported type reference ' + name);
  }
  fail('unsupported type node ' + ts.SyntaxKind[node.kind]);
}

function leanType(t) {
  switch (t) {
    case 'number': return 'Nat';
    case 'bigint': return 'Nat';
    case 'boolean': return 'Bool';
    case 'string': return 'String';
    case 'family': return 'HashFamily';
    case 'bytes': return 'Bytes';
    case 'nums': return 'List Nat';
    case 'bytesArr': return 'List Bytes';
    case 'bytesOrNull': return 'Option Bytes';
    case 'Parameters': return 'Parameters';
    case 'Primitives': return 'Primitives';
    case 'Adrs': return 'Adrs';
    case 'CoreKeyPair': return 'CoreKeyPair';
    case 'U64State': return 'U64State';
    case 'U64Limbs': return 'U64Limbs';
    default: fail('no Lean type for ' + t);
  }
}

function makeEmitter(fnSigs, constTypes, selfName, selfHeightParam) {
  let tmpId = 0;
  const fresh = (prefix = '__t') => prefix + (++tmpId);

  function emitExpr(node, env, lines, opts = {}) {
    if (ts.isParenthesizedExpression(node)) return emitExpr(node.expression, env, lines, opts);

    if (ts.isNumericLiteral(node)) {
      assert(/^\d+$/.test(node.text), 'non-decimal numeric literal ' + node.text);
      return { type: 'number', code: node.text };
    }
    if (ts.isBigIntLiteral(node)) {
      assert(/^\d+n$/.test(node.text), 'unsupported bigint literal ' + node.text);
      return { type: 'bigint', code: node.text.slice(0, -1) };
    }
    if (ts.isStringLiteral(node)) {
      if (node.text === 'SHAKE' || node.text === 'SHA2') {
        return { type: 'family', code: node.text === 'SHAKE' ? 'HashFamily.shake' : 'HashFamily.sha2' };
      }
      return { type: 'string', code: JSON.stringify(node.text) };
    }
    if (node.kind === ts.SyntaxKind.TrueKeyword) return { type: 'boolean', code: 'true' };
    if (node.kind === ts.SyntaxKind.FalseKeyword) return { type: 'boolean', code: 'false' };
    if (node.kind === ts.SyntaxKind.NullKeyword) return { type: 'null', code: 'none' };

    if (ts.isIdentifier(node)) {
      const name = node.text;
      if (env.has(name)) return { type: env.get(name), code: name };
      if (constTypes.has(name)) return { type: constTypes.get(name), code: name };
      fail('unknown identifier ' + name);
    }

    if (ts.isPropertyAccessExpression(node)) {
      const obj = emitExpr(node.expression, env, lines, opts);
      const prop = node.name.text;
      if (obj.type === 'Parameters' && PARAM_FIELDS[prop]) {
        return { type: PARAM_FIELDS[prop], code: obj.code + '.' + prop };
      }
      if (obj.type === 'Adrs' && ADRS_FIELDS[prop]) {
        return { type: ADRS_FIELDS[prop], code: obj.code + '.' + prop };
      }
      if (obj.type === 'CoreKeyPair' && KEYPAIR_FIELDS[prop]) {
        return { type: KEYPAIR_FIELDS[prop], code: obj.code + '.' + prop };
      }
      if (obj.type === 'U64State' && U64STATE_FIELDS[prop]) {
        return { type: U64STATE_FIELDS[prop], code: obj.code + '.' + prop };
      }
      if (obj.type === 'U64Limbs' && U64LIMBS_FIELDS[prop]) {
        return { type: U64LIMBS_FIELDS[prop], code: obj.code + '.' + prop };
      }
      if (obj.type === 'bytes' && prop === 'length') {
        const v = fresh('__len');
        lines.push('let ' + v + ' ← tsBytesLen ' + obj.code);
        return { type: 'number', code: v };
      }
      fail('unsupported property access ' + obj.type + '.' + prop);
    }

    if (ts.isElementAccessExpression(node)) {
      const obj = emitExpr(node.expression, env, lines, opts);
      const idx = emitExpr(node.argumentExpression, env, lines, opts);
      assert(idx.type === 'number', 'index must be number');
      const v = fresh('__el');
      if (obj.type === 'bytes') {
        lines.push('let ' + v + ' ← tsBytesGet ' + obj.code + ' ' + idx.code);
        return { type: 'number', code: v };
      }
      if (obj.type === 'nums') {
        lines.push('let ' + v + ' ← tsArrGet ' + obj.code + ' ' + idx.code);
        return { type: 'number', code: v };
      }
      fail('unsupported element access on ' + obj.type);
    }

    if (ts.isObjectLiteralExpression(node)) {
      const fields = new Map();
      for (const prop of node.properties) {
        if (ts.isPropertyAssignment(prop)) {
          assert(ts.isIdentifier(prop.name), 'object literal key must be identifier');
          fields.set(prop.name.text, emitExpr(prop.initializer, env, lines, opts));
        } else if (ts.isShorthandPropertyAssignment(prop)) {
          fields.set(prop.name.text, emitExpr(prop.name, env, lines, opts));
        } else {
          fail('unsupported object property kind ' + ts.SyntaxKind[prop.kind]);
        }
      }
      const keys = [...fields.keys()].sort().join(',');
      if (keys === Object.keys(ADRS_FIELDS).sort().join(',')) {
        const body = Object.keys(ADRS_FIELDS).map((k) => k + ' := ' + fields.get(k).code).join(', ');
        return { type: 'Adrs', code: '({ ' + body + ' } : Adrs)' };
      }
      if (keys === Object.keys(KEYPAIR_FIELDS).sort().join(',')) {
        const body = Object.keys(KEYPAIR_FIELDS).map((k) => k + ' := ' + fields.get(k).code).join(', ');
        return { type: 'CoreKeyPair', code: '({ ' + body + ' } : CoreKeyPair)' };
      }
      if (keys === Object.keys(U64STATE_FIELDS).sort().join(',')) {
        const body = Object.keys(U64STATE_FIELDS).map((k) => k + ' := ' + fields.get(k).code).join(', ');
        return { type: 'U64State', code: '({ ' + body + ' } : U64State)' };
      }
      if (keys === Object.keys(U64LIMBS_FIELDS).sort().join(',')) {
        const body = Object.keys(U64LIMBS_FIELDS).map((k) => k + ' := ' + fields.get(k).code).join(', ');
        return { type: 'U64Limbs', code: '({ ' + body + ' } : U64Limbs)' };
      }
      if (keys === Object.keys(PARAM_FIELDS).sort().join(',')) {
        const body = Object.keys(PARAM_FIELDS).map((k) => k + ' := ' + fields.get(k).code).join(', ');
        return { type: 'Parameters', code: '({ ' + body + ' } : Parameters)' };
      }
      fail('unrecognized object literal fields: ' + keys);
    }

    if (ts.isArrayLiteralExpression(node)) {
      const elems = node.elements.map((e) => emitExpr(e, env, lines, opts));
      if (elems.length === 0) return { type: 'emptyArr', code: '[]' };
      if (elems.every((e) => e.type === 'bytes')) {
        return { type: 'bytesArr', code: '[' + elems.map((e) => e.code).join(', ') + ']' };
      }
      if (elems.every((e) => e.type === 'number')) {
        return { type: 'nums', code: '[' + elems.map((e) => e.code).join(', ') + ']' };
      }
      fail('array literal must hold uniform Uint8Array or number elements');
    }

    if (ts.isConditionalExpression(node)) {
      const cond = emitExpr(node.condition, env, lines, opts);
      assert(cond.type === 'boolean', 'ternary condition must be boolean');
      const tLines = []; const fLines = [];
      const tv = emitExpr(node.whenTrue, env, tLines, opts);
      const fv = emitExpr(node.whenFalse, env, fLines, opts);
      assert(tv.type === fv.type, 'ternary branch type mismatch');
      const v = fresh('__ite');
      if (tLines.length === 0 && fLines.length === 0) {
        lines.push('let ' + v + ' := if ' + cond.code + ' then ' + tv.code + ' else ' + fv.code);
      } else {
        const tb = tLines.length === 0 ? 'pure ' + tv.code : 'do ' + tLines.join('; ') + '; pure ' + tv.code;
        const fb = fLines.length === 0 ? 'pure ' + fv.code : 'do ' + fLines.join('; ') + '; pure ' + fv.code;
        lines.push('let ' + v + ' ← if ' + cond.code + ' then (' + tb + ') else (' + fb + ')');
      }
      return { type: tv.type, code: v };
    }
    if (ts.isPrefixUnaryExpression(node) && node.operator === ts.SyntaxKind.TildeToken) {
      assert(opts.u32Mode, 'bitwise ~ only allowed inside >>> 0');
      const a = emitExpr(node.operand, env, lines, opts);
      assert(a.type === 'number', '~ requires number');
      const v = fresh('__not');
      lines.push('let ' + v + ' ← tsU32BitNot ' + a.code);
      return { type: 'number', code: v };
    }
    if (ts.isBinaryExpression(node)) {
      const op = node.operatorToken.kind;
      if (
        opts.heightPrev &&
        op === ts.SyntaxKind.MinusToken &&
        ts.isIdentifier(node.left) && node.left.text === selfHeightParam &&
        ts.isNumericLiteral(node.right) && node.right.text === '1'
      ) {
        return { type: 'number', code: opts.heightPrev };
      }
      if (op === ts.SyntaxKind.GreaterThanGreaterThanGreaterThanToken && ts.isNumericLiteral(node.right) && node.right.text === '0') {
        const l = emitExpr(node.left, env, lines, { ...opts, u32Mode: true });
        assert(l.type === 'number', '>>> 0 requires number');
        const v = fresh('__u32');
        lines.push('let ' + v + ' ← tsU32 ' + l.code);
        return { type: 'number', code: v };
      }
      const l = emitExpr(node.left, env, lines, opts);
      const r = emitExpr(node.right, env, lines, opts);

      if (op === ts.SyntaxKind.EqualsEqualsEqualsToken) {
        assert(l.type === r.type, '=== type mismatch: ' + l.type + ' vs ' + r.type);
        return { type: 'boolean', code: '(' + l.code + ' == ' + r.code + ')' };
      }
      if (op === ts.SyntaxKind.ExclamationEqualsEqualsToken) {
        assert(l.type === r.type, '!== type mismatch: ' + l.type + ' vs ' + r.type);
        return { type: 'boolean', code: '(' + l.code + ' != ' + r.code + ')' };
      }
      if (op === ts.SyntaxKind.LessThanToken) {
        assert(l.type === 'number' && r.type === 'number', '< requires number');
        return { type: 'boolean', code: '(' + l.code + ' < ' + r.code + ')' };
      }
      if (op === ts.SyntaxKind.GreaterThanToken) {
        assert(l.type === 'number' && r.type === 'number', '> requires number');
        return { type: 'boolean', code: '(' + l.code + ' > ' + r.code + ')' };
      }

      const v = fresh();
      if (l.type === 'number' && r.type === 'number') {
        const map = {
          [ts.SyntaxKind.PlusToken]: 'tsAdd',
          [ts.SyntaxKind.MinusToken]: 'tsSub',
          [ts.SyntaxKind.AsteriskToken]: 'tsMul',
          [ts.SyntaxKind.PercentToken]: 'tsMod',
          [ts.SyntaxKind.LessThanLessThanToken]: opts.u32Mode ? 'tsU32Shl' : 'tsShl32',
          [ts.SyntaxKind.BarToken]: opts.u32Mode ? 'tsU32BitOr' : 'tsBitOr32',
          [ts.SyntaxKind.GreaterThanGreaterThanGreaterThanToken]: 'tsUshr32',
          [ts.SyntaxKind.AmpersandToken]: 'tsBitAnd32',
          [ts.SyntaxKind.CaretToken]: 'tsBitXor32',
        };
        const fn = map[op];
        assert(fn, 'unsupported number operator ' + ts.SyntaxKind[op]);
        lines.push('let ' + v + ' ← ' + fn + ' ' + l.code + ' ' + r.code);
        return { type: 'number', code: v };
      }
      if (l.type === 'bigint' && r.type === 'bigint') {
        const map = {
          [ts.SyntaxKind.MinusToken]: 'tsBigSub',
          [ts.SyntaxKind.LessThanLessThanToken]: 'tsBigShl',
          [ts.SyntaxKind.GreaterThanGreaterThanToken]: 'tsBigShr',
          [ts.SyntaxKind.BarToken]: 'tsBigBitOr',
          [ts.SyntaxKind.AmpersandToken]: 'tsBigBitAnd',
        };
        const fn = map[op];
        assert(fn, 'unsupported bigint operator ' + ts.SyntaxKind[op]);
        lines.push('let ' + v + ' ← ' + fn + ' ' + l.code + ' ' + r.code);
        return { type: 'bigint', code: v };
      }
      fail('unsupported binary op ' + ts.SyntaxKind[op] + ' on (' + l.type + ', ' + r.type + ')');
    }

    if (ts.isCallExpression(node)) {
      if (ts.isPropertyAccessExpression(node.expression) && ts.isIdentifier(node.expression.expression)) {
        const recv = node.expression.expression.text;
        const prop = node.expression.name.text;
        if (recv === 'Math' && prop === 'floor') {
          assert(node.arguments.length === 1, 'Math.floor expects 1 arg');
          let inner = node.arguments[0];
          while (ts.isParenthesizedExpression(inner)) inner = inner.expression;
          assert(ts.isBinaryExpression(inner) && inner.operatorToken.kind === ts.SyntaxKind.SlashToken,
            'Math.floor argument must be integer division a / b');
          const a = emitExpr(inner.left, env, lines, opts);
          const b = emitExpr(inner.right, env, lines, opts);
          assert(a.type === 'number' && b.type === 'number', 'Math.floor division requires numbers');
          const v = fresh('__div');
          lines.push('let ' + v + ' ← tsDivFloor ' + a.code + ' ' + b.code);
          return { type: 'number', code: v };
        }
        if (recv === 'Math' && prop === 'clz32') {
          assert(node.arguments.length === 1, 'Math.clz32 expects 1 arg');
          const a = emitExpr(node.arguments[0], env, lines, opts);
          assert(a.type === 'number', 'Math.clz32 requires number');
          const v = fresh('__clz');
          lines.push('let ' + v + ' ← tsClz32 ' + a.code);
          return { type: 'number', code: v };
        }
        if (env.get(recv) === 'Primitives') {
          const args = node.arguments.map((a) => emitExpr(a, env, lines, opts));
          const v = fresh('__p');
          if (prop === 'sha256' || prop === 'sha512') {
            assert(args.length === 1 && args[0].type === 'bytes', prop + ' expects (bytes)');
            lines.push('let ' + v + ' := ' + recv + '.' + prop + ' ' + args[0].code);
            return { type: 'bytes', code: v };
          }
          if (prop === 'shake256') {
            assert(args.length === 2 && args[0].type === 'bytes' && args[1].type === 'number', 'shake256 expects (bytes, number)');
            lines.push('let ' + v + ' := ' + recv + '.shake256 ' + args[0].code + ' ' + args[1].code);
            return { type: 'bytes', code: v };
          }
          if (prop === 'hmacSha256' || prop === 'hmacSha512') {
            assert(args.length === 2 && args[0].type === 'bytes' && args[1].type === 'bytes', prop + ' expects (bytes, bytes)');
            lines.push('let ' + v + ' := ' + recv + '.' + prop + ' ' + args[0].code + ' ' + args[1].code);
            return { type: 'bytes', code: v };
          }
          if (prop === 'bytesEqual') {
            assert(args.length === 2 && args[0].type === 'bytes' && args[1].type === 'bytes', 'bytesEqual expects (bytes, bytes)');
            lines.push('let ' + v + ' := ' + recv + '.bytesEqual ' + args[0].code + ' ' + args[1].code);
            return { type: 'boolean', code: v };
          }
          fail('unsupported Primitives method ' + prop);
        }
      }

      assert(ts.isIdentifier(node.expression), 'unsupported callee kind ' + ts.SyntaxKind[node.expression.kind]);
      const callee = node.expression.text;
      const args = node.arguments.map((a) => emitExpr(a, env, lines, opts));
      const v = fresh('__r');

      if (callee === 'BigInt') {
        assert(args.length === 1 && args[0].type === 'number', 'BigInt expects (number)');
        lines.push('let ' + v + ' ← tsBigOfNum ' + args[0].code);
        return { type: 'bigint', code: v };
      }
      if (callee === 'Number') {
        assert(args.length === 1 && args[0].type === 'bigint', 'Number expects (bigint)');
        lines.push('let ' + v + ' ← tsNumOfBig ' + args[0].code);
        return { type: 'number', code: v };
      }
      if (callee === 'concat') {
        assert(args.length === 1 && args[0].type === 'bytesArr', 'concat expects (Uint8Array[])');
        lines.push('let ' + v + ' ← tsBytesConcat ' + args[0].code);
        return { type: 'bytes', code: v };
      }
      if (callee === 'zeroBytes') {
        assert(args.length === 1 && args[0].type === 'number', 'zeroBytes expects (number)');
        lines.push('let ' + v + ' ← tsZeroBytes ' + args[0].code);
        return { type: 'bytes', code: v };
      }
      if (callee === 'sliceBytes') {
        assert(args.length === 3 && args[0].type === 'bytes' && args[1].type === 'number' && args[2].type === 'number',
          'sliceBytes expects (bytes, number, number)');
        lines.push('let ' + v + ' ← tsBytesSlice ' + args[0].code + ' ' + args[1].code + ' ' + args[2].code);
        return { type: 'bytes', code: v };
      }
      if (callee === 'bytesFromNumbers') {
        assert(args.length === 1 && args[0].type === 'nums', 'bytesFromNumbers expects (number[])');
        lines.push('let ' + v + ' ← tsBytesFromNums ' + args[0].code);
        return { type: 'bytes', code: v };
      }
      if (callee === 'concatNums') {
        assert(args.length === 2 && args[0].type === 'nums' && args[1].type === 'nums', 'concatNums expects (nums, nums)');
        lines.push('let ' + v + ' := ' + args[0].code + ' ++ ' + args[1].code);
        return { type: 'nums', code: v };
      }

      const sig = fnSigs.get(callee);
      assert(sig, 'unknown function call ' + callee);
      assert(args.length === sig.params.length, 'arity mismatch calling ' + callee);
      for (let i = 0; i < args.length; i++) {
        assert(args[i].type === sig.params[i].type,
          'arg ' + i + ' type mismatch calling ' + callee + ': got ' + args[i].type + ', expected ' + sig.params[i].type);
      }
      lines.push('let ' + v + ' ← ' + callee + (args.length ? ' ' + args.map((a) => a.code).join(' ') : ''));
      return { type: sig.ret, code: v };
    }

    fail('unsupported expression kind ' + ts.SyntaxKind[node.kind] + ': ' + node.getText());
  }

  function collectMutations(stmts, outerLet, outerArrs) {
    const mutated = new Set();
    function visit(n) {
      if (ts.isBinaryExpression(n) && n.operatorToken.kind === ts.SyntaxKind.EqualsToken) {
        assert(ts.isIdentifier(n.left), 'assignment target must be identifier');
        if (outerLet.has(n.left.text)) mutated.add(n.left.text);
      } else if (
        ts.isCallExpression(n) &&
        ts.isPropertyAccessExpression(n.expression) &&
        ts.isIdentifier(n.expression.expression) &&
        n.expression.name.text === 'push'
      ) {
        const arr = n.expression.expression.text;
        if (outerArrs.has(arr)) mutated.add(arr);
      }
      ts.forEachChild(n, visit);
    }
    for (const s of stmts) visit(s);
    return [...mutated];
  }

  function emitStmts(stmts, idx, env, letVars, arrVars, retType, indent, opts = {}, freshEmpty = new Set()) {
    const pad = ' '.repeat(indent);
    const lines = [];
    const emitLine = (l) => lines.push(pad + l);

    for (let i = idx; i < stmts.length; i++) {
      const s = stmts[i];

      if (ts.isVariableStatement(s)) {
        const isLet = (s.declarationList.flags & ts.NodeFlags.Let) !== 0;
        const isConst = (s.declarationList.flags & ts.NodeFlags.Const) !== 0;
        assert(isLet || isConst, 'only const and let declarations allowed');
        assert(s.declarationList.declarations.length === 1, 'single declaration per statement');
        const decl = s.declarationList.declarations[0];
        assert(ts.isIdentifier(decl.name) && decl.initializer, 'simple initialized var required');
        const name = decl.name.text;
        const exprLines = [];
        const val = emitExpr(decl.initializer, env, exprLines, opts);
        for (const l of exprLines) emitLine(l);
        let t = val.type;
        if (t === 'emptyArr') {
          t = parseTypeNode(decl.type);
          arrVars.add(name);
          freshEmpty.add(name);
        }
        if (isLet) letVars.add(name);
        env.set(name, t);
        emitLine('let ' + name + ' : ' + leanType(t) + ' := ' + val.code);
        continue;
      }

      if (ts.isExpressionStatement(s)) {
        const e = s.expression;
        if (ts.isBinaryExpression(e) && e.operatorToken.kind === ts.SyntaxKind.EqualsToken) {
          assert(ts.isIdentifier(e.left), 'assignment LHS must be identifier');
          const name = e.left.text;
          assert(letVars.has(name), 'cannot assign to non-let variable ' + name);
          const exprLines = [];
          const val = emitExpr(e.right, env, exprLines, opts);
          for (const l of exprLines) emitLine(l);
          assert(val.type === env.get(name), 'assignment type mismatch for ' + name);
          emitLine('let ' + name + ' := ' + val.code);
          continue;
        }
        if (
          ts.isCallExpression(e) &&
          ts.isPropertyAccessExpression(e.expression) &&
          ts.isIdentifier(e.expression.expression) &&
          e.expression.name.text === 'push'
        ) {
          const arr = e.expression.expression.text;
          assert(arrVars.has(arr) && e.arguments.length === 1, 'invalid push on ' + arr);
          const exprLines = [];
          const val = emitExpr(e.arguments[0], env, exprLines, opts);
          for (const l of exprLines) emitLine(l);
          emitLine('let ' + arr + ' := ' + arr + ' ++ [' + val.code + ']');
          continue;
        }
        fail('unsupported expression statement: ' + s.getText());
      }

      if (ts.isReturnStatement(s)) {
        assert(s.expression && i === stmts.length - 1, 'return must be last statement in block');
        const exprLines = [];
        const val = emitExpr(s.expression, env, exprLines, opts);
        for (const l of exprLines) emitLine(l);
        if (retType === 'bytesOrNull') {
          if (val.type === 'null') emitLine('pure none');
          else {
            assert(val.type === 'bytes', 'expected bytes or null');
            emitLine('pure (some ' + val.code + ')');
          }
        } else {
          assert(val.type === retType, 'return type mismatch: got ' + val.type + ', expected ' + retType);
          emitLine('pure ' + val.code);
        }
        return lines;
      }

      if (ts.isWhileStatement(s)) {
        assert(
          ts.isBinaryExpression(s.expression) &&
          s.expression.operatorToken.kind === ts.SyntaxKind.LessThanToken &&
          ts.isIdentifier(s.expression.left) && s.expression.left.text === 'bits' &&
          ts.isIdentifier(s.expression.right) && s.expression.right.text === 'b' &&
          ts.isBlock(s.statement) && s.statement.statements.length === 3,
          'only the bounded base2b while (bits < b) loop is allowed in CoreTS'
        );
        const bodyTxt = s.statement.statements.map((st) => st.getText().replace(/\s+/g, '')).join('');
        assert(
          bodyTxt === 'total=(total<<8)+bytes[inp];inp=inp+1;bits=bits+8;',
          'unexpected while body: ' + bodyTxt
        );
        emitLine('let (inp, bits, total) ← tsWhileFill bytes b inp bits total');
        continue;
      }

      if (ts.isForStatement(s)) {
        assert(s.initializer && ts.isVariableDeclarationList(s.initializer) &&
          (s.initializer.flags & ts.NodeFlags.Let) !== 0 &&
          s.initializer.declarations.length === 1, 'for-loop must initialize one let variable');
        const decl = s.initializer.declarations[0];
        assert(ts.isIdentifier(decl.name) && decl.initializer &&
          ts.isNumericLiteral(decl.initializer) && decl.initializer.text === '0',
          'for-loop must start at 0');
        const idxVar = decl.name.text;
        assert(s.condition && ts.isBinaryExpression(s.condition) &&
          s.condition.operatorToken.kind === ts.SyntaxKind.LessThanToken &&
          ts.isIdentifier(s.condition.left) && s.condition.left.text === idxVar,
          'for-loop condition must be i < bound');
        assert(s.incrementor && ts.isPostfixUnaryExpression(s.incrementor) &&
          s.incrementor.operator === ts.SyntaxKind.PlusPlusToken &&
          ts.isIdentifier(s.incrementor.operand) && s.incrementor.operand.text === idxVar,
          'for-loop increment must be i++');
        assert(ts.isBlock(s.statement), 'for-loop body must be block');

        const boundLines = [];
        const bound = emitExpr(s.condition.right, env, boundLines, opts);
        assert(bound.type === 'number', 'for-loop bound must be number');
        for (const l of boundLines) emitLine(l);

        const bodyStmts = s.statement.statements;
        const mutated = collectMutations(bodyStmts, letVars, arrVars);
        assert(mutated.length >= 1, 'for-loop must update state or push to array');

        const lastStmt = bodyStmts[bodyStmts.length - 1];
        const isPureMap =
          mutated.length === 1 &&
          arrVars.has(mutated[0]) &&
          freshEmpty.has(mutated[0]) &&
          ts.isExpressionStatement(lastStmt) &&
          ts.isCallExpression(lastStmt.expression) &&
          ts.isPropertyAccessExpression(lastStmt.expression.expression) &&
          ts.isIdentifier(lastStmt.expression.expression.expression) &&
          lastStmt.expression.expression.expression.text === mutated[0] &&
          lastStmt.expression.expression.name.text === 'push' &&
          collectMutations(bodyStmts.slice(0, -1), letVars, arrVars).length === 0;

        if (isPureMap) {
          const arr = mutated[0];
          freshEmpty.delete(arr);
          const innerEnv = new Map(env);
          innerEnv.set(idxVar, 'number');
          const innerLet = new Set(letVars);
          const innerArr = new Set(arrVars);
          emitLine('let ' + arr + ' ← tsMapRange ' + bound.code + ' (fun ' + idxVar + ' => do');
          const prefixLines = emitStmts(bodyStmts.slice(0, -1), 0, innerEnv, innerLet, innerArr, null, indent + 2, opts);
          for (const l of prefixLines) lines.push(l);
          const elemLines = [];
          const elem = emitExpr(lastStmt.expression.arguments[0], innerEnv, elemLines, opts);
          for (const l of elemLines) lines.push(' '.repeat(indent + 2) + l);
          lines.push(' '.repeat(indent + 2) + 'pure ' + elem.code + ')');
        } else {
          for (const m of mutated) freshEmpty.delete(m);
          const tuplePat = mutated.length === 1 ? mutated[0] : '(' + mutated.join(', ') + ')';
          const innerEnv = new Map(env);
          innerEnv.set(idxVar, 'number');
          const innerLet = new Set(letVars);
          const innerArr = new Set(arrVars);
          emitLine('let ' + tuplePat + ' ← tsForRange ' + bound.code + ' ' + tuplePat + ' (fun ' + tuplePat + ' ' + idxVar + ' => do');
          const innerLines = emitStmts(bodyStmts, 0, innerEnv, innerLet, innerArr, null, indent + 2, opts);
          for (const l of innerLines) lines.push(l);
          lines.push(' '.repeat(indent + 2) + 'pure ' + tuplePat + ')');
        }
        continue;
      }

      if (ts.isIfStatement(s)) {
        assert(ts.isBlock(s.thenStatement), 'if branch must be block');
        const thenStmts = s.thenStatement.statements;
        const thenReturns = thenStmts.length > 0 && ts.isReturnStatement(thenStmts[thenStmts.length - 1]);

        const condLines = [];
        const cond = emitExpr(s.expression, env, condLines, opts);
        assert(cond.type === 'boolean', 'if condition must be boolean');
        for (const l of condLines) emitLine(l);

        if (thenReturns) {
          assert(!s.elseStatement, 'returning if-statement must not have else block');
          const isHeightBase =
            selfHeightParam &&
            ts.isBinaryExpression(s.expression) &&
            s.expression.operatorToken.kind === ts.SyntaxKind.EqualsEqualsEqualsToken &&
            ts.isIdentifier(s.expression.left) && s.expression.left.text === selfHeightParam &&
            ts.isNumericLiteral(s.expression.right) && s.expression.right.text === '0';

          emitLine('if ' + cond.code + ' then do');
          const thenEnv = new Map(env);
          const thenLines = emitStmts(thenStmts, 0, thenEnv, new Set(letVars), new Set(arrVars), retType, indent + 2, opts);
          for (const l of thenLines) lines.push(l);
          if (isHeightBase) {
            const hPrev = '__hPrev';
            emitLine('else match hsub : tsSub ' + selfHeightParam + ' 1 with');
            emitLine('  | .error e => .error e');
            emitLine('  | .ok ' + hPrev + ' => do');
            const restLines = emitStmts(stmts, i + 1, new Map(env), new Set(letVars), new Set(arrVars), retType, indent + 4, { ...opts, heightPrev: hPrev });
            for (const l of restLines) lines.push(l);
          } else {
            emitLine('else do');
            const restLines = emitStmts(stmts, i + 1, new Map(env), new Set(letVars), new Set(arrVars), retType, indent + 2, opts);
            for (const l of restLines) lines.push(l);
          }
          return lines;
        } else {
          const elseStmts = s.elseStatement ? (assert(ts.isBlock(s.elseStatement), 'else must be block'), s.elseStatement.statements) : [];
          const mutated = [...new Set([
            ...collectMutations(thenStmts, letVars, arrVars),
            ...collectMutations(elseStmts, letVars, arrVars),
          ])];
          assert(mutated.length >= 1, 'non-returning if must mutate outer variable');
          const tuplePat = mutated.length === 1 ? mutated[0] : '(' + mutated.join(', ') + ')';
          emitLine('let ' + tuplePat + ' ← if ' + cond.code + ' then do');
          const thenLines = emitStmts(thenStmts, 0, new Map(env), new Set(letVars), new Set(arrVars), null, indent + 2, opts);
          for (const l of thenLines) lines.push(l);
          lines.push(' '.repeat(indent + 2) + 'pure ' + tuplePat);
          if (elseStmts.length > 0) {
            emitLine('else do');
            const elseLines = emitStmts(elseStmts, 0, new Map(env), new Set(letVars), new Set(arrVars), null, indent + 2, opts);
            for (const l of elseLines) lines.push(l);
            lines.push(' '.repeat(indent + 2) + 'pure ' + tuplePat);
          } else {
            emitLine('else pure ' + tuplePat);
          }
          continue;
        }
      }

      fail('unsupported statement kind ' + ts.SyntaxKind[s.kind] + ': ' + s.getText());
    }
    return lines;
  }

  return { emitExpr, emitStmts };
}

function functionCallsSelf(fnNode, name) {
  let found = false;
  function visit(n) {
    if (ts.isCallExpression(n) && ts.isIdentifier(n.expression) && n.expression.text === name) found = true;
    ts.forEachChild(n, visit);
  }
  visit(fnNode.body);
  return found;
}

function extractParams(sourceText) {
  const sf = parseSource('src/params.ts', sourceText);
  const fnSigs = new Map();
  const constTypes = new Map();
  const out = [
    'import CoreTS.Semantics',
    '',
    '/-! Auto-generated from src/params.ts by formal/extract/extract-core.mjs. Do not edit by hand. -/',
    '',
    'namespace Generated.Params',
    'open CoreTS',
    '',
  ];

  for (const stmt of sf.statements) {
    if (ts.isTypeAliasDeclaration(stmt) || ts.isInterfaceDeclaration(stmt)) continue;
    if (ts.isFunctionDeclaration(stmt)) {
      const name = stmt.name.text;
      if (name === 'getParameters') continue;
      assert(name === 'buildParameters', 'unexpected function in src/params.ts: ' + name);
      const params = stmt.parameters.map((p) => ({ name: p.name.text, type: parseTypeNode(p.type) }));
      const ret = parseTypeNode(stmt.type);
      fnSigs.set(name, { params, ret });
      const env = new Map(params.map((p) => [p.name, p.type]));
      const { emitStmts } = makeEmitter(fnSigs, constTypes, name, null);
      const paramList = params.map((p) => '(' + p.name + ' : ' + leanType(p.type) + ')').join(' ');
      out.push('def ' + name + ' ' + paramList + ' : TSM (' + leanType(ret) + ') := do');
      out.push(...emitStmts(stmt.body.statements, 0, env, new Set(), new Set(), ret, 2));
      out.push('');
      continue;
    }
    if (ts.isVariableStatement(stmt)) {
      const decl = stmt.declarationList.declarations[0];
      const name = decl.name.text;
      if (name === 'PARAMETER_NAMES' || name === 'PARAMETERS') continue;
      assert(name.startsWith('SLH_DSA_'), 'unexpected const in src/params.ts: ' + name);
      const init = decl.initializer;
      assert(
        ts.isCallExpression(init) &&
        ts.isPropertyAccessExpression(init.expression) &&
        ts.isIdentifier(init.expression.expression) && init.expression.expression.text === 'Object' &&
        init.expression.name.text === 'freeze' &&
        init.arguments.length === 1,
        name + ' must be Object.freeze(buildParameters(...))'
      );
      const call = init.arguments[0];
      assert(ts.isCallExpression(call) && ts.isIdentifier(call.expression) && call.expression.text === 'buildParameters',
        name + ' must call buildParameters');
      const { emitExpr } = makeEmitter(fnSigs, constTypes, null, null);
      const lines = [];
      const res = emitExpr(call, new Map(), lines);
      assert(res.type === 'Parameters', name + ' must evaluate to Parameters');
      out.push('def ' + name + ' : TSM Parameters := do');
      for (const l of lines) out.push('  ' + l);
      out.push('  pure ' + res.code);
      out.push('');
      continue;
    }
    fail('unsupported top-level statement in src/params.ts: ' + ts.SyntaxKind[stmt.kind]);
  }

  out.push('end Generated.Params', '');
  return out.join('\n');
}

function extractCore(sourceText) {
  const sf = parseSource('src/core.ts', sourceText);
  const fnSigs = new Map();
  const constTypes = new Map();
  const out = [
    'import CoreTS.Semantics',
    '',
    '/-! Auto-generated from src/core.ts by formal/extract/extract-core.mjs. Do not edit by hand. -/',
    '',
    'set_option linter.unusedVariables false',
    'namespace Generated.Core',
    'open CoreTS',
    '',
  ];

  for (const stmt of sf.statements) {
    if (ts.isImportDeclaration(stmt)) {
      const mod = stmt.moduleSpecifier.text;
      assert(mod === './params.js' || mod === './core-runtime.js', 'forbidden import ' + mod);
      continue;
    }
    if (ts.isInterfaceDeclaration(stmt)) continue;
    if (ts.isVariableStatement(stmt)) {
      assert((stmt.declarationList.flags & ts.NodeFlags.Const) !== 0, 'top-level vars must be const');
      const decl = stmt.declarationList.declarations[0];
      const name = decl.name.text;
      const t = parseTypeNode(decl.type);
      assert(t === 'number' && ts.isNumericLiteral(decl.initializer), 'top-level const ' + name + ' must be numeric literal');
      constTypes.set(name, 'number');
      out.push('def ' + name + ' : Nat := ' + decl.initializer.text);
      continue;
    }
    if (ts.isFunctionDeclaration(stmt)) {
      const name = stmt.name.text;
      const params = stmt.parameters.map((p) => {
        assert(!p.initializer && !p.dotDotDotToken && !p.questionToken, 'optional/rest param unsupported in ' + name);
        return { name: p.name.text, type: parseTypeNode(p.type) };
      });
      const ret = parseTypeNode(stmt.type);
      fnSigs.set(name, { params, ret });
      const isRec = functionCallsSelf(stmt, name);
      const heightParam = isRec ? 'height' : null;
      if (isRec) assert(params.some((p) => p.name === 'height' && p.type === 'number'), 'recursive ' + name + ' must have height: number');
      const env = new Map(params.map((p) => [p.name, p.type]));
      const { emitStmts } = makeEmitter(fnSigs, constTypes, name, heightParam);
      const paramList = params.map((p) => '(' + p.name + ' : ' + leanType(p.type) + ')').join(' ');
      out.push('');
      out.push('def ' + name + (paramList ? ' ' + paramList : '') + ' : TSM (' + leanType(ret) + ') := do');
      out.push(...emitStmts(stmt.body.statements, 0, env, new Set(), new Set(), ret, 2));
      if (isRec) {
        out.push('termination_by ' + heightParam);
        out.push('decreasing_by all_goals (simp [tsSub] at hsub; split at hsub <;> cases hsub; omega)');
      }
      continue;
    }
    fail('unsupported top-level statement in src/core.ts: ' + ts.SyntaxKind[stmt.kind]);
  }

  out.push('', 'end Generated.Core', '');
  return out.join('\n');
}

function extractPrimitives(sourceText) {
  const sf = parseSource('src/primitives.ts', sourceText);
  const fnSigs = new Map();
  const constTypes = new Map();
  const out = [
    'import CoreTS.Semantics', '',
    '/-! Auto-generated from src/primitives.ts by formal/extract/extract-core.mjs. Do not edit by hand. -/', '',
    'set_option linter.unusedVariables false', 'set_option maxRecDepth 2048', 'namespace Generated.Primitives', 'open CoreTS', '',
  ];
  for (const stmt of sf.statements) {
    if (ts.isImportDeclaration(stmt) || ts.isInterfaceDeclaration(stmt) || ts.isTypeAliasDeclaration(stmt)) continue;
    if (ts.isVariableStatement(stmt)) {
      const decl = stmt.declarationList.declarations[0];
      const name = decl.name.text;
      if (name === 'VERIFIED_PRIMITIVES') continue;
      const t = parseTypeNode(decl.type);
      assert(t === 'nums' && ts.isArrayLiteralExpression(decl.initializer), 'top-level primitives const must be readonly number[]');
      const vals = decl.initializer.elements.map((e) => { assert(ts.isNumericLiteral(e), 'table entry must be numeric literal'); return e.text; });
      constTypes.set(name, 'nums');
      out.push('def ' + name + ' : List Nat := [' + vals.join(', ') + ']', '');
      continue;
    }
    if (ts.isFunctionDeclaration(stmt)) {
      const name = stmt.name.text;
      assert(!functionCallsSelf(stmt, name), 'unexpected recursion in src/primitives.ts: ' + name);
      const params = stmt.parameters.map((p) => ({ name: p.name.text, type: parseTypeNode(p.type) }));
      const ret = parseTypeNode(stmt.type);
      fnSigs.set(name, { params, ret });
      const env = new Map(params.map((p) => [p.name, p.type]));
      const { emitStmts } = makeEmitter(fnSigs, constTypes, name, null);
      const paramStr = params.map((p) => '(' + p.name + ' : ' + leanType(p.type) + ')').join(' ');
      out.push('def ' + name + ' ' + paramStr + ' : TSM (' + leanType(ret) + ') := do');
      out.push(...emitStmts(stmt.body.statements, 0, env, new Set(), new Set(), ret, 2), '');
      continue;
    }
    fail('unsupported top-level statement in src/primitives.ts: ' + ts.SyntaxKind[stmt.kind]);
  }
  out.push('end Generated.Primitives', '');
  return out.join('\n');
}

function runSelfTest() {
  const paramsSrc = fs.readFileSync(path.join(root, 'src/params.ts'), 'utf8');
  const coreSrc = fs.readFileSync(path.join(root, 'src/core.ts'), 'utf8');
  const baseCore = extractCore(coreSrc);

  const badCases = [
    ['shadow BigInt', coreSrc.replace('export function toInt', 'const BigInt = 1;\nexport function toInt')],
    ['class declaration', coreSrc + '\nexport class Evil { x = 1; }\n'],
    ['throw statement', coreSrc.replace('return false;', 'throw new Error("x");')],
    ['arbitrary while loop', coreSrc.replace('while (bits < b)', 'while (bits < 100)')],
    ['unannotated parameter', coreSrc.replace('export function toInt(bytes: Uint8Array)', 'export function toInt(bytes)')],
    ['forbidden import', 'import fs from "node:fs";\n' + coreSrc],
  ];
  for (const [label, mutated] of badCases) {
    let rejected = false;
    try { extractCore(mutated); } catch { rejected = true; }
    assert(rejected, 'self-test failed: ' + label + ' was not rejected');
  }

  const semanticMutations = [
    ['change WOTS_HASH', coreSrc.replace('export const WOTS_HASH: number = 0;', 'export const WOTS_HASH: number = 1;')],
    ['change shift in toInt', coreSrc.replace('value = (value << 8n) | BigInt(bytes[i]);', 'value = (value << 7n) | BigInt(bytes[i]);')],
    ['change context bound', coreSrc.replace('if (ctx.length > 255)', 'if (ctx.length > 254)')],
    ['change chain start', coreSrc.replace('withWord3(adrs, start + j)', 'withWord3(adrs, start + j + 1)')],
  ];
  for (const [label, mutated] of semanticMutations) {
    const out = extractCore(mutated);
    assert(out !== baseCore, 'self-test failed: ' + label + ' produced identical Lean output');
  }

  const baseParams = extractParams(paramsSrc);
  const mutParams = extractParams(paramsSrc.replace('16, 63, 7, 12, 14, 30', '16, 64, 7, 12, 14, 30'));
  assert(mutParams !== baseParams, 'self-test failed: parameter table mutation produced identical Lean output');
  console.log('CoreTS extractor self-tests passed (' + badCases.length + ' rejection + ' + (semanticMutations.length + 1) + ' sensitivity checks)');
}

function main() {
  const mode = process.argv[2] || '--write';
  if (mode === '--self-test') { runSelfTest(); return; }
  const paramsSrc = fs.readFileSync(path.join(root, 'src/params.ts'), 'utf8');
  const primSrc = fs.readFileSync(path.join(root, 'src/primitives.ts'), 'utf8');
  const coreSrc = fs.readFileSync(path.join(root, 'src/core.ts'), 'utf8');
  const genParams = extractParams(paramsSrc);
  const genPrims = extractPrimitives(primSrc);
  const genCore = extractCore(coreSrc);

  const paramsOut = path.join(root, 'formal/Generated/Params.lean');
  const primsOut = path.join(root, 'formal/Generated/Primitives.lean');
  const coreOut = path.join(root, 'formal/Generated/Core.lean');

  if (mode === '--check') {
    const curParams = fs.existsSync(paramsOut) ? fs.readFileSync(paramsOut, 'utf8') : '';
    const curPrims = fs.existsSync(primsOut) ? fs.readFileSync(primsOut, 'utf8') : '';
    const curCore = fs.existsSync(coreOut) ? fs.readFileSync(coreOut, 'utf8') : '';
    assert(curParams === genParams, 'formal/Generated/Params.lean is stale; run extract-core.mjs');
    assert(curPrims === genPrims, 'formal/Generated/Primitives.lean is stale; run extract-core.mjs');
    assert(curCore === genCore, 'formal/Generated/Core.lean is stale; run extract-core.mjs');
    console.log('CoreTS extraction freshness check passed (Params.lean + Primitives.lean + Core.lean match src/)');
    return;
  }
  if (mode === '--write') {
    fs.mkdirSync(path.dirname(paramsOut), { recursive: true });
    fs.writeFileSync(paramsOut, genParams, 'utf8');
    fs.writeFileSync(primsOut, genPrims, 'utf8');
    fs.writeFileSync(coreOut, genCore, 'utf8');
    console.log('Extracted Params (' + genParams.split('\n').length + '), Primitives (' + genPrims.split('\n').length + '), Core (' + genCore.split('\n').length + ')');
    return;
  }
  fail('unknown mode ' + mode);
}

main();
