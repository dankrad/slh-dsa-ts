#!/usr/bin/env node
/** Syntax-only, fail-closed 1-to-1 AST dumper from compiled dist/{params,index}.js to formal/Generated/PublicDistAst.lean. */
import fs from 'node:fs';
import path from 'node:path';
import { fileURLToPath } from 'node:url';
import ts from 'typescript';

const __dirname = path.dirname(fileURLToPath(import.meta.url));
const ROOT = path.resolve(__dirname, '../..');
const OUT_FILE = path.join(ROOT, 'formal/Generated/PublicDistAst.lean');

function fail(node, sf, msg) {
  const { line, character } = sf.getLineAndCharacterOfPosition(node.getStart(sf));
  throw new Error(
    sf.fileName + ':' + (line + 1) + ':' + (character + 1) + ': ' + msg + ': ' + node.getText(sf).slice(0, 80),
  );
}

function leanStr(s) {
  return '"' + s.replace(/\\/g, '\\\\').replace(/"/g, '\\"') + '"';
}

function dumpBinOp(kind, node, sf) {
  switch (kind) {
    case ts.SyntaxKind.PlusToken: return '.add';
    case ts.SyntaxKind.MinusToken: return '.sub';
    case ts.SyntaxKind.AsteriskToken: return '.mul';
    case ts.SyntaxKind.SlashToken: return '.div';
    case ts.SyntaxKind.LessThanLessThanToken: return '.shl';
    case ts.SyntaxKind.EqualsEqualsEqualsToken: return '.eq';
    case ts.SyntaxKind.ExclamationEqualsEqualsToken: return '.neq';
    case ts.SyntaxKind.LessThanToken: return '.lt';
    case ts.SyntaxKind.GreaterThanToken: return '.gt';
    case ts.SyntaxKind.AmpersandAmpersandToken: return '.logAnd';
    case ts.SyntaxKind.BarBarToken: return '.logOr';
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
  if (ts.isStringLiteral(node) || ts.isNoSubstitutionTemplateLiteral(node)) {
    return '(.str ' + leanStr(node.text) + ')';
  }
  if (ts.isTemplateExpression(node)) {
    const parts = [];
    if (node.head.text.length > 0) parts.push('(.str ' + leanStr(node.head.text) + ')');
    for (const span of node.templateSpans) {
      parts.push(dumpExpr(span.expression, sf));
      if (span.literal.text.length > 0) parts.push('(.str ' + leanStr(span.literal.text) + ')');
    }
    return '(.template [' + parts.join(', ') + '])';
  }
  if (node.kind === ts.SyntaxKind.TrueKeyword) return '(.bool true)';
  if (node.kind === ts.SyntaxKind.FalseKeyword) return '(.bool false)';
  if (ts.isIdentifier(node)) {
    if (node.text === 'undefined') return '.undef';
    return '(.var ' + leanStr(node.text) + ')';
  }
  if (ts.isArrayLiteralExpression(node)) {
    return '(.arr [' + node.elements.map((e) => dumpExpr(e, sf)).join(', ') + '])';
  }
  if (ts.isObjectLiteralExpression(node)) {
    const fields = node.properties.map((prop) => {
      if (ts.isShorthandPropertyAssignment(prop)) {
        return '(' + leanStr(prop.name.text) + ', .var ' + leanStr(prop.name.text) + ')';
      }
      if (ts.isPropertyAssignment(prop)) {
        const k = (ts.isIdentifier(prop.name) || ts.isStringLiteral(prop.name))
          ? prop.name.text : fail(prop, sf, 'obj key');
        return '(' + leanStr(k) + ', ' + dumpExpr(prop.initializer, sf) + ')';
      }
      fail(prop, sf, 'obj prop');
    }).join(', ');
    return '(.obj [' + fields + '])';
  }
  if (ts.isPropertyAccessExpression(node)) {
    return '(.prop ' + dumpExpr(node.expression, sf) + ' ' + leanStr(node.name.text) + ')';
  }
  if (ts.isElementAccessExpression(node)) {
    return '(.index ' + dumpExpr(node.expression, sf) + ' ' + dumpExpr(node.argumentExpression, sf) + ')';
  }
  if (ts.isPrefixUnaryExpression(node)) {
    if (node.operator === ts.SyntaxKind.ExclamationToken) {
      return '(.unop .logNot ' + dumpExpr(node.operand, sf) + ')';
    }
    fail(node, sf, 'unsupported unop');
  }
  if (ts.isBinaryExpression(node)) {
    if (node.operatorToken.kind === ts.SyntaxKind.InstanceOfKeyword) {
      if (ts.isIdentifier(node.right) && node.right.text === 'Uint8Array') {
        return '(.instanceofBytes ' + dumpExpr(node.left, sf) + ')';
      }
      fail(node, sf, 'unsupported instanceof target');
    }
    return '(.binop ' + dumpBinOp(node.operatorToken.kind, node, sf) + ' ' + dumpExpr(node.left, sf) + ' ' + dumpExpr(node.right, sf) + ')';
  }
  if (ts.isConditionalExpression(node)) {
    return '(.cond ' + dumpExpr(node.condition, sf) + ' ' + dumpExpr(node.whenTrue, sf) + ' ' + dumpExpr(node.whenFalse, sf) + ')';
  }
  if (ts.isNewExpression(node)) {
    const args = node.arguments ? node.arguments : [];
    if (ts.isIdentifier(node.expression) && node.expression.text === 'Uint8Array' && args.length === 1) {
      return '(.newUint8Array ' + dumpExpr(args[0], sf) + ')';
    }
    if (ts.isPropertyAccessExpression(node.expression) &&
        ts.isIdentifier(node.expression.expression) &&
        node.expression.expression.text === 'WebAssembly' &&
        args.length === 1) {
      if (node.expression.name.text === 'Module') return '(.newWasmModule ' + dumpExpr(args[0], sf) + ')';
      if (node.expression.name.text === 'Instance') return '(.newWasmInstance ' + dumpExpr(args[0], sf) + ')';
    }
    fail(node, sf, 'unsupported new expression');
  }
  if (ts.isCallExpression(node)) {
    const args = node.arguments.map((a) => dumpExpr(a, sf)).join(', ');
    if (ts.isIdentifier(node.expression)) {
      return '(.call ' + leanStr(node.expression.text) + ' [' + args + '])';
    }
    if (ts.isPropertyAccessExpression(node.expression)) {
      return '(.mcall ' + dumpExpr(node.expression.expression, sf) + ' ' + leanStr(node.expression.name.text) + ' [' + args + '])';
    }
    fail(node, sf, 'unsupported call target');
  }
  fail(node, sf, 'unsupported expr ' + ts.SyntaxKind[node.kind]);
}

function dumpBlock(node, sf) {
  return ts.isBlock(node) ? node.statements.map((st) => dumpStmt(st, sf)) : [dumpStmt(node, sf)];
}

function dumpStmt(node, sf) {
  if (ts.isVariableStatement(node)) {
    if (node.declarationList.declarations.length !== 1) fail(node, sf, 'multi-var');
    const d = node.declarationList.declarations[0];
    if (!ts.isIdentifier(d.name) || !d.initializer) fail(d, sf, 'var decl');
    return '.decl ' + leanStr(d.name.text) + ' ' + dumpExpr(d.initializer, sf);
  }
  if (ts.isExpressionStatement(node)) {
    const e = node.expression;
    if (ts.isBinaryExpression(e) && e.operatorToken.kind === ts.SyntaxKind.EqualsToken && ts.isIdentifier(e.left)) {
      return '.assign ' + leanStr(e.left.text) + ' ' + dumpExpr(e.right, sf);
    }
    return '.expr ' + dumpExpr(e, sf);
  }
  if (ts.isIfStatement(node)) {
    return '.ifStmt ' + dumpExpr(node.expression, sf) + ' [' + dumpBlock(node.thenStatement, sf).join(', ') + '] [' + (node.elseStatement ? dumpBlock(node.elseStatement, sf).join(', ') : '') + ']';
  }
  if (ts.isWhileStatement(node)) {
    return '.whileStmt ' + dumpExpr(node.expression, sf) + ' [' + dumpBlock(node.statement, sf).join(', ') + ']';
  }
  if (ts.isReturnStatement(node)) {
    if (!node.expression) fail(node, sf, 'empty ret');
    return '.ret ' + dumpExpr(node.expression, sf);
  }
  if (ts.isThrowStatement(node)) {
    const e = node.expression;
    if (ts.isNewExpression(e) && ts.isIdentifier(e.expression) && e.arguments && e.arguments.length === 1) {
      if (e.expression.text === 'TypeError') return '.throwErr .typeError ' + dumpExpr(e.arguments[0], sf);
      if (e.expression.text === 'RangeError') return '.throwErr .rangeError ' + dumpExpr(e.arguments[0], sf);
    }
    fail(node, sf, 'unsupported throw');
  }
  if (ts.isTryStatement(node)) {
    if (node.catchClause || !node.finallyBlock) fail(node, sf, 'only try/finally supported');
    return '.tryFinally [' + dumpBlock(node.tryBlock, sf).join(', ') + '] [' + dumpBlock(node.finallyBlock, sf).join(', ') + ']';
  }
  fail(node, sf, 'unsupported stmt ' + ts.SyntaxKind[node.kind]);
}

function dumpParams(params, sf) {
  return params.map((p) => {
    if (!ts.isIdentifier(p.name)) fail(p, sf, 'param');
    if (p.initializer) {
      return '{ name := ' + leanStr(p.name.text) + ', defaultVal := some ' + dumpExpr(p.initializer, sf) + ' }';
    }
    return '{ name := ' + leanStr(p.name.text) + ' }';
  });
}

function dumpFile(relPath, allowedImports, allowReExport) {
  const src = fs.readFileSync(path.join(ROOT, relPath), 'utf8');
  const sf = ts.createSourceFile(relPath, src, ts.ScriptTarget.ES2022, true, ts.ScriptKind.JS);
  const consts = [];
  const fns = [];
  const seenImports = new Set();
  for (const st of sf.statements) {
    if (ts.isImportDeclaration(st)) {
      const mod = ts.isStringLiteral(st.moduleSpecifier) ? st.moduleSpecifier.text : fail(st, sf, 'import specifier');
      if (!allowedImports.has(mod)) fail(st, sf, 'unexpected import ' + mod);
      seenImports.add(mod);
      continue;
    }
    if (ts.isExportDeclaration(st)) {
      if (!allowReExport) fail(st, sf, 'unexpected export declaration');
      continue;
    }
    if (ts.isVariableStatement(st)) {
      if (st.declarationList.declarations.length !== 1) fail(st, sf, 'top decl');
      const d = st.declarationList.declarations[0];
      if (!ts.isIdentifier(d.name) || !d.initializer) fail(d, sf, 'top decl');
      consts.push({ name: d.name.text, init: dumpExpr(d.initializer, sf) });
      continue;
    }
    if (ts.isFunctionDeclaration(st)) {
      if (!st.name || !st.body) fail(st, sf, 'fn decl');
      fns.push({
        name: st.name.text,
        params: dumpParams(st.parameters, sf),
        body: st.body.statements.map((s) => dumpStmt(s, sf)),
      });
      continue;
    }
    fail(st, sf, 'unexpected top-level stmt ' + ts.SyntaxKind[st.kind]);
  }
  for (const req of allowedImports) {
    if (!seenImports.has(req)) throw new Error(relPath + ': missing expected import ' + req);
  }
  return { consts, fns };
}

function generate() {
  const params = dumpFile('dist/params.js', new Set(), false);
  const index = dumpFile(
    'dist/index.js',
    new Set(['node:crypto', './params.js', './primitives.js', './slh-dsa-wasm-bytes.js']),
    true,
  );
  const allConsts = [...params.consts, ...index.consts];
  const allFns = [...params.fns, ...index.fns];

  const out = [];
  out.push('import PublicJS.Syntax');
  out.push('');
  out.push('/-! Auto-generated 1-to-1 PublicJS AST from compiled `dist/params.js` and `dist/index.js`.');
  out.push('Generated by `formal/extract/dump-public-ast.mjs`. Do not edit by hand. -/');
  out.push('');
  out.push('namespace Generated.PublicDistAst');
  out.push('');
  out.push('open PublicJS');
  out.push('');
  for (const fn of allFns) {
    out.push('def fn_' + fn.name + ' : PFunc := {');
    out.push('  name := ' + leanStr(fn.name) + ',');
    out.push('  params := [' + fn.params.join(', ') + '],');
    out.push('  body := [');
    for (let i = 0; i < fn.body.length; i++) {
      out.push('    ' + fn.body[i] + (i + 1 < fn.body.length ? ',' : ''));
    }
    out.push('  ]');
    out.push('}');
    out.push('');
  }
  out.push('def publicDistProgram : PProgram := {');
  out.push('  consts := [');
  for (let i = 0; i < allConsts.length; i++) {
    out.push('    { name := ' + leanStr(allConsts[i].name) + ', init := ' + allConsts[i].init + ' }' + (i + 1 < allConsts.length ? ',' : ''));
  }
  out.push('  ],');
  out.push('  funcs := [' + allFns.map((f) => 'fn_' + f.name).join(', ') + ']');
  out.push('}');
  out.push('');
  out.push('end Generated.PublicDistAst');
  out.push('');
  return out.join('\n');
}

const mode = process.argv[2] ?? '--check';
const rendered = generate();
if (mode === '--write') {
  fs.writeFileSync(OUT_FILE, rendered, 'utf8');
  console.log('Wrote ' + path.relative(ROOT, OUT_FILE) + ' (' + rendered.length + ' bytes)');
} else if (mode === '--check') {
  const existing = fs.existsSync(OUT_FILE) ? fs.readFileSync(OUT_FILE, 'utf8') : '';
  if (existing !== rendered) {
    console.error('Generated PublicDistAst.lean is out of sync with dist/{params,index}.js. Run --write.');
    process.exit(1);
  }
  console.log('PublicDistAst.lean matches dist/{params,index}.js 1-to-1 (' + rendered.length + ' bytes)');
} else {
  console.error('Unknown mode: ' + mode);
  process.exit(2);
}
