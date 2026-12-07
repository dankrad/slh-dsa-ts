#!/usr/bin/env node
/** Syntax-only, fail-closed 1-to-1 AST dumper from compiled dist/*.js to formal/Generated/DistAst.lean. */
import fs from 'node:fs';
import path from 'node:path';
import { fileURLToPath } from 'node:url';
import ts from 'typescript';
const __dirname = path.dirname(fileURLToPath(import.meta.url));
const ROOT = path.resolve(__dirname, '../..');
const OUT_FILE = path.join(ROOT, 'formal/Generated/DistAst.lean');
const PARAMS_SKIP = new Set(['PARAMETER_NAMES', 'PARAMETERS', 'getParameters']);
function fail(node, sf, msg) {
  const { line, character } = sf.getLineAndCharacterOfPosition(node.getStart(sf));
  throw new Error(sf.fileName + ":" + (line + 1) + ":" + (character + 1) + ": " + msg + ": " + node.getText(sf).slice(0, 80));
}
function leanStr(s) { return '"' + s.replace(/\\/g, '\\\\').replace(/"/g, '\\"') + '"'; }
function dumpBinOp(kind, node, sf) {
  switch (kind) {
    case ts.SyntaxKind.PlusToken: return '.add';
    case ts.SyntaxKind.MinusToken: return '.sub';
    case ts.SyntaxKind.AsteriskToken: return '.mul';
    case ts.SyntaxKind.SlashToken: return '.div';
    case ts.SyntaxKind.PercentToken: return '.mod';
    case ts.SyntaxKind.LessThanLessThanToken: return '.shl';
    case ts.SyntaxKind.GreaterThanGreaterThanToken: return '.shr';
    case ts.SyntaxKind.GreaterThanGreaterThanGreaterThanToken: return '.ushr';
    case ts.SyntaxKind.AmpersandToken: return '.bitAnd';
    case ts.SyntaxKind.BarToken: return '.bitOr';
    case ts.SyntaxKind.CaretToken: return '.bitXor';
    case ts.SyntaxKind.EqualsEqualsEqualsToken: return '.eq';
    case ts.SyntaxKind.ExclamationEqualsEqualsToken: return '.neq';
    case ts.SyntaxKind.LessThanToken: return '.lt';
    case ts.SyntaxKind.GreaterThanToken: return '.gt';
    default: fail(node, sf, 'unsupported binop ' + ts.SyntaxKind[kind]);
  }
}
function dumpExpr(node, sf) {
  if (ts.isParenthesizedExpression(node)) return dumpExpr(node.expression, sf);
  if (ts.isNumericLiteral(node)) {
    const n = Number(node.text);
    if (!Number.isInteger(n) || n < 0 || n > Number.MAX_SAFE_INTEGER) fail(node, sf, 'non-safe-nat literal');
    return '(.num ' + n + ')';
  }
  if (ts.isBigIntLiteral(node)) {
    const b = BigInt(node.text.slice(0, -1));
    if (b < 0n) fail(node, sf, 'negative bigint');
    return '(.big ' + b.toString() + ')';
  }
  if (ts.isStringLiteral(node)) return '(.str ' + leanStr(node.text) + ')';
  if (node.kind === ts.SyntaxKind.TrueKeyword) return '(.bool true)';
  if (node.kind === ts.SyntaxKind.FalseKeyword) return '(.bool false)';
  if (node.kind === ts.SyntaxKind.NullKeyword) return '.null';
  if (ts.isIdentifier(node)) return '(.var ' + leanStr(node.text) + ')';
  if (ts.isArrayLiteralExpression(node)) return '(.arr [' + node.elements.map((e) => dumpExpr(e, sf)).join(', ') + '])';
  if (ts.isObjectLiteralExpression(node)) {
    const fields = node.properties.map((prop) => {
      if (ts.isShorthandPropertyAssignment(prop)) return '(' + leanStr(prop.name.text) + ', .var ' + leanStr(prop.name.text) + ')';
      if (ts.isPropertyAssignment(prop)) {
        const k = (ts.isIdentifier(prop.name) || ts.isStringLiteral(prop.name)) ? prop.name.text : fail(prop, sf, 'obj key');
        return '(' + leanStr(k) + ', ' + dumpExpr(prop.initializer, sf) + ')';
      }
      fail(prop, sf, 'obj prop');
    }).join(', ');
    return '(.obj [' + fields + '])';
  }
  if (ts.isPropertyAccessExpression(node)) return '(.prop ' + dumpExpr(node.expression, sf) + ' ' + leanStr(node.name.text) + ')';
  if (ts.isElementAccessExpression(node)) return '(.index ' + dumpExpr(node.expression, sf) + ' ' + dumpExpr(node.argumentExpression, sf) + ')';
  if (ts.isPrefixUnaryExpression(node)) {
    const op = node.operator === ts.SyntaxKind.TildeToken ? '.bitNot' : node.operator === ts.SyntaxKind.ExclamationToken ? '.logNot' : fail(node, sf, 'unop');
    return '(.unop ' + op + ' ' + dumpExpr(node.operand, sf) + ')';
  }
  if (ts.isBinaryExpression(node)) return '(.binop ' + dumpBinOp(node.operatorToken.kind, node, sf) + ' ' + dumpExpr(node.left, sf) + ' ' + dumpExpr(node.right, sf) + ')';
  if (ts.isConditionalExpression(node)) return '(.cond ' + dumpExpr(node.condition, sf) + ' ' + dumpExpr(node.whenTrue, sf) + ' ' + dumpExpr(node.whenFalse, sf) + ')';
  if (ts.isCallExpression(node)) {
    const args = node.arguments.map((a) => dumpExpr(a, sf)).join(', ');
    if (ts.isIdentifier(node.expression)) return '(.call ' + leanStr(node.expression.text) + ' [' + args + '])';
    if (ts.isPropertyAccessExpression(node.expression)) return '(.mcall ' + dumpExpr(node.expression.expression, sf) + ' ' + leanStr(node.expression.name.text) + ' [' + args + '])';
    fail(node, sf, 'call target');
  }
  fail(node, sf, 'unsupported expr ' + ts.SyntaxKind[node.kind]);
}
function dumpBlock(node, sf) { return ts.isBlock(node) ? node.statements.map((st) => dumpStmt(st, sf)) : [dumpStmt(node, sf)]; }
function dumpStmt(node, sf) {
  if (ts.isVariableStatement(node)) {
    if (node.declarationList.declarations.length !== 1) fail(node, sf, 'multi-var');
    const d = node.declarationList.declarations[0];
    if (!ts.isIdentifier(d.name) || !d.initializer) fail(d, sf, 'var decl');
    return '.decl ' + leanStr(d.name.text) + ' ' + dumpExpr(d.initializer, sf);
  }
  if (ts.isExpressionStatement(node)) {
    const e = node.expression;
    if (ts.isBinaryExpression(e) && e.operatorToken.kind === ts.SyntaxKind.EqualsToken && ts.isIdentifier(e.left)) return '.assign ' + leanStr(e.left.text) + ' ' + dumpExpr(e.right, sf);
    if (ts.isCallExpression(e) && ts.isPropertyAccessExpression(e.expression) && e.expression.name.text === 'push' && ts.isIdentifier(e.expression.expression) && e.arguments.length === 1) return '.push ' + leanStr(e.expression.expression.text) + ' ' + dumpExpr(e.arguments[0], sf);
    fail(node, sf, 'expr stmt');
  }
  if (ts.isIfStatement(node)) {
    return '.ifStmt ' + dumpExpr(node.expression, sf) + ' [' + dumpBlock(node.thenStatement, sf).join(', ') + '] [' + (node.elseStatement ? dumpBlock(node.elseStatement, sf).join(', ') : '') + ']';
  }
  if (ts.isForStatement(node)) {
    const init = node.initializer, cond = node.condition, inc = node.incrementor;
    if (!init || !ts.isVariableDeclarationList(init) || init.declarations.length !== 1) fail(node, sf, 'for init');
    const d = init.declarations[0];
    if (!ts.isIdentifier(d.name) || !d.initializer || !ts.isNumericLiteral(d.initializer) || Number(d.initializer.text) !== 0) fail(node, sf, 'for init 0');
    const idxVar = d.name.text;
    if (!cond || !ts.isBinaryExpression(cond) || cond.operatorToken.kind !== ts.SyntaxKind.LessThanToken || !ts.isIdentifier(cond.left) || cond.left.text !== idxVar) fail(node, sf, 'for cond');
    if (!inc || !ts.isPostfixUnaryExpression(inc) || inc.operator !== ts.SyntaxKind.PlusPlusToken || !ts.isIdentifier(inc.operand) || inc.operand.text !== idxVar) fail(node, sf, 'for inc');
    return '.forRange ' + leanStr(idxVar) + ' ' + dumpExpr(cond.right, sf) + ' [' + dumpBlock(node.statement, sf).join(', ') + ']';
  }
  if (ts.isWhileStatement(node)) return '.whileStmt ' + dumpExpr(node.expression, sf) + ' [' + dumpBlock(node.statement, sf).join(', ') + ']';
  if (ts.isReturnStatement(node)) { if (!node.expression) fail(node, sf, 'empty ret'); return '.ret ' + dumpExpr(node.expression, sf); }
  fail(node, sf, 'stmt ' + ts.SyntaxKind[node.kind]);
}
function dumpFile(relPath, skipNames) {
  const src = fs.readFileSync(path.join(ROOT, relPath), "utf8");
  const sf = ts.createSourceFile(relPath, src, ts.ScriptTarget.ES2022, true, ts.ScriptKind.JS);
  const consts = [], fns = [];
  for (const st of sf.statements) {
    if (ts.isImportDeclaration(st)) continue;
    if (ts.isVariableStatement(st)) {
      if (st.declarationList.declarations.length !== 1) fail(st, sf, 'top decl');
      const d = st.declarationList.declarations[0];
      if (!ts.isIdentifier(d.name) || !d.initializer) fail(d, sf, 'top decl');
      if (skipNames.has(d.name.text)) continue;
      consts.push({ name: d.name.text, init: dumpExpr(d.initializer, sf) }); continue;
    }
    if (ts.isFunctionDeclaration(st)) {
      if (!st.name || !st.body) fail(st, sf, 'fn decl');
      if (skipNames.has(st.name.text)) continue;
      const params = st.parameters.map((p) => ts.isIdentifier(p.name) ? leanStr(p.name.text) : fail(p, sf, 'param'));
      fns.push({ name: st.name.text, params, body: st.body.statements.map((s) => dumpStmt(s, sf)) }); continue;
    }
    fail(st, sf, 'top stmt ' + ts.SyntaxKind[st.kind]);
  }
  return { consts, fns };
}
function dumpPrimitivesBridge(relPath) {
  const src = fs.readFileSync(path.join(ROOT, relPath), "utf8");
  const sf = ts.createSourceFile(relPath, src, ts.ScriptTarget.ES2022, true, ts.ScriptKind.JS);
  const expectedFns = new Set([
    'ensureCapacity', 'sha256Core', 'sha512Core', 'shake256Core',
    'hmacSha256Core', 'hmacSha512Core', 'bytesEqualCore',
  ]);
  const expectedConsts = new Set([
    'IO_BASE', 'PAGE_SIZE', 'MAX_IO_END',
    'wasmModule', 'wasmInstance', 'wasmExports', 'memView', 'VERIFIED_PRIMITIVES',
  ]);
  const seenFns = new Set();
  const consts = [];
  let sawWasmImport = false;
  for (const st of sf.statements) {
    if (ts.isImportDeclaration(st)) {
      if (ts.isStringLiteral(st.moduleSpecifier) && st.moduleSpecifier.text === './primitives-wasm-bytes.js') {
        sawWasmImport = true;
      }
      continue;
    }
    if (ts.isVariableStatement(st)) {
      if (st.declarationList.declarations.length !== 1) fail(st, sf, 'top decl');
      const d = st.declarationList.declarations[0];
      if (!ts.isIdentifier(d.name) || !d.initializer) fail(d, sf, 'top decl');
      if (!expectedConsts.has(d.name.text)) fail(d, sf, 'unexpected primitives const ' + d.name.text);
      if (d.name.text === 'VERIFIED_PRIMITIVES') {
        consts.push({ name: d.name.text, init: dumpExpr(d.initializer, sf) });
      }
      continue;
    }
    if (ts.isFunctionDeclaration(st)) {
      if (!st.name || !st.body) fail(st, sf, 'fn decl');
      if (!expectedFns.has(st.name.text)) fail(st, sf, 'unexpected primitives fn ' + st.name.text);
      seenFns.add(st.name.text);
      continue;
    }
    fail(st, sf, 'top stmt ' + ts.SyntaxKind[st.kind]);
  }
  if (!sawWasmImport) throw new Error(relPath + ': missing import from ./primitives-wasm-bytes.js');
  for (const fn of expectedFns) {
    if (!seenFns.has(fn)) throw new Error(relPath + ': missing Wasm host wrapper ' + fn);
  }
  if (consts.length !== 1) throw new Error(relPath + ': missing VERIFIED_PRIMITIVES');
  return { consts, fns: [] };
}
function generateLean() {
  const p = dumpFile('dist/params.js', PARAMS_SKIP);
  const pr = dumpPrimitivesBridge('dist/primitives.js');
  const c = dumpFile('dist/core.js', new Set());
  const allConsts = [...p.consts, ...pr.consts, ...c.consts];
  const allFns = [...p.fns, ...pr.fns, ...c.fns];
  const lines = ['-- AUTO-GENERATED by formal/extract/dump-js-ast.mjs from compiled dist/*.js. Do not edit by hand.', 'import CoreJS.Syntax', '', 'namespace Generated.DistAst', '', 'open CoreJS', ''];
  for (const fn of allFns) {
    lines.push('def fn_' + fn.name + ' : FnDef :=');
    lines.push('  { name := ' + leanStr(fn.name) + ', params := [' + fn.params.join(', ') + '], body := [');
    for (let i = 0; i < fn.body.length; i++) lines.push('      ' + fn.body[i] + (i + 1 < fn.body.length ? ',' : ''));
    lines.push('    ] }', '');
  }
  for (const co of allConsts) {
    lines.push('def const_' + co.name + ' : ConstDef :=');
    lines.push('  { name := ' + leanStr(co.name) + ', init := ' + co.init + ' }', '');
  }
  lines.push('def distConsts : List ConstDef := [' + allConsts.map((co) => 'const_' + co.name).join(', ') + ']', '');
  lines.push('def distFns : List FnDef := [' + allFns.map((fn) => 'fn_' + fn.name).join(', ') + ']', '');
  lines.push('def distProgram : Program := { consts := distConsts, fns := distFns }', '', 'end Generated.DistAst', '');
  return lines.join('\n');
}
const mode = process.argv[2] ?? '--check';
const rendered = generateLean();
if (mode === '--write') { fs.writeFileSync(OUT_FILE, rendered, 'utf8'); console.log('Wrote ' + path.relative(ROOT, OUT_FILE) + ' (' + rendered.split('\n').length + ' lines)'); }
else if (mode === '--check') { const ex = fs.existsSync(OUT_FILE) ? fs.readFileSync(OUT_FILE, 'utf8') : ''; if (ex !== rendered) { console.error('AST mismatch'); process.exit(1); } console.log('DistAst.lean matches dist/*.js 1-to-1.'); }
else { console.error('Usage: dump-js-ast.mjs [--write | --check]'); process.exit(2); }
