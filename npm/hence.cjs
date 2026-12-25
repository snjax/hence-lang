#!/usr/bin/env node
'use strict';

const fs = require('node:fs');
const os = require('node:os');
const path = require('node:path');
const { createHash } = require('node:crypto');
const { execFileSync, spawnSync } = require('node:child_process');
const { version } = require('../package.json');

// Lake needs a writable project even with a read-only system npm prefix.
// Install a complete tree atomically so concurrent first calls can share it.
function engine() {
  const digest = fs.readFileSync(path.join(__dirname, 'engine.sha256'), 'utf8').trim();
  if (!/^[0-9a-f]{64}$/.test(digest)) throw Error('Invalid engine digest');
  const xdg = process.env.XDG_CACHE_HOME;
  const cache = path.join(xdg && path.isAbsolute(xdg) ? xdg : path.join(os.homedir(), '.cache'), 'hence');
  fs.mkdirSync(cache, { recursive: true, mode: 0o700 });
  const stat = fs.lstatSync(cache);
  if (!stat.isDirectory() || stat.uid !== process.getuid() || (stat.mode & 0o022)) {
    throw Error('Use a private XDG_CACHE_HOME. Unsafe cache directory ' + cache);
  }
  const root = path.join(cache, digest);
  if (fs.existsSync(root)) return root;
  const archive = fs.readFileSync(path.join(__dirname, 'engine.tar.gz'));
  if (createHash('sha256').update(archive).digest('hex') !== digest) {
    throw Error('Corrupt engine archive. Reinstall the Hence package.');
  }
  const stage = fs.mkdtempSync(path.join(cache, '.install-'));
  try {
    const env = { ...process.env };
    delete env.TAR_OPTIONS;
    execFileSync('tar', ['-xzf', '-', '-C', stage], { env, input: archive, stdio: ['pipe', 'inherit', 'inherit'] });
    try {
      fs.renameSync(stage, root);
    } catch (error) {
      if (!['EEXIST', 'ENOTEMPTY'].includes(error.code)) throw error;
    }
  } finally {
    fs.rmSync(stage, { recursive: true, force: true });
  }
  return root;
}

function main(args) {
  if (args.length === 1 && ['--version', '-V'].includes(args[0])) {
    console.log('hence ' + version);
    return;
  }
  const root = engine();
  const python = path.join(root, 'python/bin/python3.12');
  const env = { ...process.env };
  for (const key of Object.keys(env)) {
    if (key.startsWith('PYTHON') || key === 'LEAN_PATH' || key === 'LEAN_SRC_PATH') delete env[key];
  }
  env.PYTHONNOUSERSITE = '1';
  env.PYTHONDONTWRITEBYTECODE = '1';
  env.HENCE_SOLVER_PYTHON = python;
  env.ELAN_TOOLCHAIN = fs.readFileSync(path.join(root, 'lean-toolchain'), 'utf8').trim();
  if (args.length && args[0] !== 'examples' && !args.includes('--help') && !args.includes('-h')) {
    if (!env.PATH?.split(path.delimiter).some(p => fs.existsSync(path.join(p, 'lake')))) {
      throw Error('Install Elan (https://lean-lang.org/install/) and add lake to PATH.');
    }
  }
  // Ctrl-C reaches both processes. This one waits for the last words of the other, so that they come before the prompt.
  process.on('SIGINT', () => {});
  const result = spawnSync(python, ['-E', '-s', '-B', path.join(root, 'scripts/hence.py'), ...args],
    { env, stdio: 'inherit' });
  if (result.error) throw result.error;
  // A shell ends a loop only if the signal ends this process too.
  const signal = result.signal ?? (result.status === 130 ? 'SIGINT' : null);
  process.removeAllListeners('SIGINT');
  if (signal) process.kill(process.pid, signal);
  else process.exitCode = result.status;
}

try {
  main(process.argv.slice(2));
} catch (error) {
  console.error('hence: ' + error.message);
  process.exitCode = 1;
}
