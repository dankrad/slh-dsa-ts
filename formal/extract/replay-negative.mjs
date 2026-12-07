#!/usr/bin/env node
/** Verify that semantic mutations to src/core.ts break the extracted Lean proofs. */
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import { fileURLToPath } from 'node:url';
import { spawnSync } from 'node:child_process';

const root = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '../..');

const cases = [
  {
    name: 'mutate toInt shift (8n -> 7n)',
    target: 'Proofs.Bytes',
    mutate: (src) => src.replace('value = (value << 8n) | BigInt(bytes[i]);', 'value = (value << 7n) | BigInt(bytes[i]);'),
  },
  {
    name: 'mutate context upper bound (255 -> 254)',
    target: 'Proofs.SlhDsa',
    mutate: (src) => src.replace('if (ctx.length > 255)', 'if (ctx.length > 254)'),
  },
];

for (const c of cases) {
  const tmp = fs.mkdtempSync(path.join(os.tmpdir(), 'slh-dsa-neg-'));
  try {
    fs.cpSync(path.join(root, 'src'), path.join(tmp, 'src'), { recursive: true });
    fs.cpSync(path.join(root, 'formal'), path.join(tmp, 'formal'), { recursive: true });
    fs.symlinkSync(path.join(root, 'node_modules'), path.join(tmp, 'node_modules'));
    const corePath = path.join(tmp, 'src/core.ts');
    const orig = fs.readFileSync(corePath, 'utf8');
    const mutated = c.mutate(orig);
    if (mutated === orig) throw new Error('Mutation had no effect: ' + c.name);
    fs.writeFileSync(corePath, mutated, 'utf8');

    const ex = spawnSync(process.execPath, ['formal/extract/extract-core.mjs', '--write'], { cwd: tmp, encoding: 'utf8' });
    if (ex.status !== 0) throw new Error('Extractor failed unexpectedly on ' + c.name + ': ' + ex.stderr);

    const build = spawnSync('lake', ['build', c.target], { cwd: path.join(tmp, 'formal'), encoding: 'utf8' });
    if (build.status === 0) throw new Error('Negative replay unexpectedly PASSED for: ' + c.name);
    console.log('Negative replay rejected as expected: ' + c.name);
  } finally {
    fs.rmSync(tmp, { recursive: true, force: true });
  }
}
