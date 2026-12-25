#!/usr/bin/env node
'use strict';

const fs = require('node:fs');
const os = require('node:os');
const path = require('node:path');
const { createHash } = require('node:crypto');
const { spawn } = require('node:child_process');
const { version } = require('../package.json');

// Runs a program and waits for its end. `kill` and a closed terminal reach this process, so it passes them on: the program
// ends Lean and removes what it has begun. After Ctrl-C the program has the signal already and ignores the second one. Its last
// words come before the next prompt, since this process waits for them.
function run(command, args, options, input) {
  return new Promise((resolve, reject) => {
    const child = spawn(command, args, options);
    const signals = ['SIGINT', 'SIGTERM', 'SIGHUP'];
    let interrupted = false;
    const pass = signal => { interrupted ||= signal === 'SIGINT'; child.kill(signal); };
    signals.forEach(x => process.on(x, pass));
    let answer = '';
    child.stdio[3]?.on('data', data => { answer += data; });
    child.stdin?.on('error', () => {}).end(input);  // the exit code says why it did not read everything
    child.on('error', reject);
    child.on('close', (status, signal) => resolve({ status, signal, answer, interrupted }));
    child.on('close', () => signals.forEach(x => process.off(x, pass)));
  });
}

// Lake needs a writable project even with a read-only system npm prefix.
// Install a complete tree atomically so concurrent first calls can share it.
async function engine() {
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
  // Remains of a start that was killed or lost its power. Another first call can be unpacking right now.
  for (const name of fs.readdirSync(cache).filter(x => x.startsWith('.install-')).map(x => path.join(cache, x))) {
    if (Date.now() - (fs.statSync(name, { throwIfNoEntry: false })?.ctimeMs ?? Infinity) > 3600e3) fs.rmSync(name, { recursive: true, force: true });
  }
  const stage = fs.mkdtempSync(path.join(cache, '.install-'));
  try {
    const env = { ...process.env };
    delete env.TAR_OPTIONS;
    const { status, signal } = await run('tar', ['-xzf', '-', '-C', stage], { env, stdio: ['pipe', 'inherit', 'inherit'] }, archive);
    if (signal) throw Error('stopped');
    if (status) throw Error(`The engine cannot be unpacked in ${cache}`);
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

// The digest is only checked when the archive is unpacked. Later a full disk or a power failure can have damaged the folder.
function damaged(root, why) {
  return Error(`${why}. The engine in ${root} may be damaged. If this happens again, remove that folder, and the next command unpacks and compiles it anew.`);
}

async function main(args) {
  if (args.length === 1 && ['--version', '-V'].includes(args[0])) {
    console.log('hence ' + version);
    return;
  }
  const root = await engine();
  const python = path.join(root, 'python/bin/python3.12');
  const env = { ...process.env };
  for (const key of Object.keys(env)) {
    if (key.startsWith('PYTHON') || key === 'LEAN_PATH' || key === 'LEAN_SRC_PATH') delete env[key];
  }
  env.PYTHONNOUSERSITE = '1';
  env.PYTHONDONTWRITEBYTECODE = '1';
  env.HENCE_SOLVER_PYTHON = python;
  try {
    env.ELAN_TOOLCHAIN = fs.readFileSync(path.join(root, 'lean-toolchain'), 'utf8').trim();
  } catch (error) {
    throw damaged(root, error.message);
  }
  if (args.length && args[0] !== 'examples' && !args.includes('--help') && !args.includes('-h')) {
    if (!env.PATH?.split(path.delimiter).some(p => fs.existsSync(path.join(p, 'lake')))) {
      throw Error('Install Elan (https://lean-lang.org/install/) and add lake to PATH.');
    }
  }
  // Descriptor 3 is for `answered` in scripts/hence.py. Without it an empty file in the engine would end with 0, as if everything were verified.
  env.HENCE_ANSWER = '3';
  const { status, signal, answer, interrupted } = await run(python, ['-E', '-s', '-B', path.join(root, 'scripts/hence.py'), ...args],
    { env, stdio: ['inherit', 'inherit', 'inherit', 'pipe'] }).catch(error => { throw damaged(root, error.message); });
  if (signal) process.kill(process.pid, signal);
  else if (answer !== `answered ${status}`) throw damaged(root, 'The command ended without an answer');
  else if (interrupted && status === 130) process.kill(process.pid, 'SIGINT');  // a shell ends a loop only if the signal ends this process too
  else process.exitCode = status;
}

main(process.argv.slice(2)).catch(error => {
  console.error('hence: ' + error.message);
  process.exitCode = error.message === 'stopped' ? 130 : 1;
});
