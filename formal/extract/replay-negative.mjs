#!/usr/bin/env node
/** Verify that semantic mutations to src/core.ts and src/index.ts break the extracted Lean proofs. */
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import { fileURLToPath } from 'node:url';
import { spawnSync } from 'node:child_process';

const root = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '../..');

const cases = [
  {
    name: 'mutate core.ts toInt shift (8n -> 7n)',
    kind: 'core',
    file: 'src/core.ts',
    target: 'Proofs.Bytes',
    mutate: (src) => src.replace('value = (value << 8n) | BigInt(bytes[i]);', 'value = (value << 7n) | BigInt(bytes[i]);'),
  },
  {
    name: 'mutate core.ts context upper bound (255 -> 254)',
    kind: 'core',
    file: 'src/core.ts',
    target: 'Proofs.SlhDsa',
    mutate: (src) => src.replace('if (ctx.length > 255)', 'if (ctx.length > 254)'),
  },
  {
    name: 'mutate index.ts public sign context upper bound (255 -> 254)',
    kind: 'public',
    file: 'src/index.ts',
    target: 'Proofs.PublicDistVerified',
    mutate: (src) => src.replace('if (context.length > 255)', 'if (context.length > 254)'),
  },
  {
    name: 'mutate index.ts omit IO_BASE..IO_END finally wipe in keygen',
    kind: 'public',
    file: 'src/index.ts',
    target: 'Proofs.PublicDistVerified',
    mutate: (src) => src.replace('memView.fill(0, IO_BASE, IO_END);', '/* omitted wipe */'),
  },
];

for (const c of cases) {
  const tmp = fs.mkdtempSync(path.join(os.tmpdir(), 'slh-dsa-neg-'));
  try {
    fs.cpSync(path.join(root, 'src'), path.join(tmp, 'src'), { recursive: true });
    fs.cpSync(path.join(root, 'formal'), path.join(tmp, 'formal'), { recursive: true });
    fs.symlinkSync(path.join(root, 'node_modules'), path.join(tmp, 'node_modules'));
    if (c.kind === 'public') {
      fs.cpSync(path.join(root, 'tsconfig.json'), path.join(tmp, 'tsconfig.json'));
      fs.cpSync(path.join(root, 'package.json'), path.join(tmp, 'package.json'));
    }
    const targetPath = path.join(tmp, c.file);
    const orig = fs.readFileSync(targetPath, 'utf8');
    const mutated = c.mutate(orig);
    if (mutated === orig) throw new Error('Mutation had no effect: ' + c.name);
    fs.writeFileSync(targetPath, mutated, 'utf8');

    if (c.kind === 'core') {
      const ex = spawnSync(process.execPath, ['formal/extract/extract-core.mjs', '--write'], { cwd: tmp, encoding: 'utf8' });
      if (ex.status !== 0) throw new Error('Extractor failed unexpectedly on ' + c.name + ': ' + ex.stderr);
    } else {
      const tsc = spawnSync(path.join(tmp, 'node_modules/.bin/tsc'), ['-p', 'tsconfig.json'], { cwd: tmp, encoding: 'utf8' });
      if (tsc.status !== 0) throw new Error('tsc failed unexpectedly on ' + c.name + ': ' + tsc.stderr + tsc.stdout);
      const dump = spawnSync(process.execPath, ['formal/extract/dump-public-ast.mjs', '--write'], { cwd: tmp, encoding: 'utf8' });
      if (dump.status !== 0) throw new Error('dump-public-ast failed unexpectedly on ' + c.name + ': ' + dump.stderr);
    }

    const build = spawnSync('lake', ['build', c.target], { cwd: path.join(tmp, 'formal'), encoding: 'utf8' });
    if (build.status === 0) throw new Error('Negative replay unexpectedly PASSED for: ' + c.name);
    console.log('Negative replay rejected as expected: ' + c.name);
  } finally {
    fs.rmSync(tmp, { recursive: true, force: true });
  }
}
