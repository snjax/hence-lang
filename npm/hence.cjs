#!/usr/bin/env node
'use strict';

const fs = require('node:fs');
const os = require('node:os');
const path = require('node:path');
const { createHash } = require('node:crypto');
const { spawn } = require('node:child_process');
const { version } = require('../package.json');

const SIGNALS = ['SIGINT', 'SIGTERM', 'SIGHUP'];

// Runs a program and waits for its end. `kill` and a closed terminal reach this process, so it passes them on: the program
// ends Lean and removes what it has begun. After Ctrl-C the program has the signal already and ignores the second one. Its last
// words come before the next prompt, since this process waits for them.
function run(command, args, options, input) {
  return new Promise((resolve, reject) => {
    let interrupted = false;
    // Before the child starts. Otherwise a signal that comes in between ends this process alone. Until `spawn` is through, it waits.
    const pass = signal => { interrupted ||= signal === 'SIGINT'; child.kill(signal); };
    SIGNALS.forEach(x => process.on(x, pass));
    const child = spawn(command, args, options);
    let answer = '';
    child.stdio[3]?.on('data', data => { answer += data; });
    child.stdin?.on('error', () => {}).end(input);  // the exit code says why it did not read everything
    child.on('error', reject);
    child.on('close', (status, signal) => resolve({ status, signal, answer, interrupted }));
    child.on('close', () => SIGNALS.forEach(x => process.off(x, pass)));
  });
}

const sha256 = data => createHash('sha256').update(data).digest('hex');
const LIST = 'unpacked.sha256';

// Every file with its digest, and the digest of that list in front. Python may write its __pycache__ again.
function listed(root) {
  const rows = [], folders = [''];
  for (const folder of folders) {
    for (const entry of fs.readdirSync(path.join(root, folder), { withFileTypes: true })) {
      const name = path.join(folder, entry.name);
      if (!entry.isDirectory()) rows.push(`${sha256(fs.readFileSync(path.join(root, name)))}  ${name}\n`);
      else if (entry.name !== '__pycache__') folders.push(name);
    }
  }
  return { folders, text: `${sha256(rows.join(''))}\n${rows.join('')}` };
}

// Without this a power failure could leave a folder with its final name and empty files in it. It takes some seconds.
async function written(root, stopped) {
  const { folders, text } = listed(root);
  fs.writeFileSync(path.join(root, LIST), text);
  const names = [...text.trim().split('\n').slice(1).map(row => row.slice(66)), LIST, ...folders];
  await Promise.all(Array.from({ length: 16 }, async () => {
    while (names.length && !stopped()) {
      const file = await fs.promises.open(path.join(root, names.pop()));
      try { await file.sync(); } finally { await file.close(); }
    }
  }));
}

// An empty program ends with 0, as if everything were verified. All files together take about 0.1 s.
function intact(root) {
  try {
    const [head, ...rows] = fs.readFileSync(path.join(root, LIST), 'utf8').split(/(?<=\n)/);
    if (head !== sha256(rows.join('')) + '\n') throw Error(LIST + ' has changed');
    for (const row of rows) {
      const name = row.slice(66, -1);
      if (sha256(fs.readFileSync(path.join(root, name))) !== row.slice(0, 64)) throw Error(name + ' has changed');
    }
  } catch (error) {
    throw Error(`The engine in ${root} is damaged: ${error.message}. Remove that folder, and the next command unpacks and compiles it anew.`);
  }
  return root;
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
  if (fs.existsSync(root)) return intact(root);
  const archive = fs.readFileSync(path.join(__dirname, 'engine.tar.gz'));
  if (sha256(archive) !== digest) {
    throw Error('Corrupt engine archive. Reinstall the Hence package.');
  }
  // Remains of a start that was killed or lost its power. Another first call can be unpacking right now.
  for (const name of fs.readdirSync(cache).filter(x => x.startsWith('.install-')).map(x => path.join(cache, x))) {
    if (Date.now() - (fs.statSync(name, { throwIfNoEntry: false })?.ctimeMs ?? Infinity) > 3600e3) fs.rmSync(name, { recursive: true, force: true });
  }
  // From before the folder is there until it has its name or is gone, no signal ends this process without the lines below.
  let stopped = false;
  const stop = () => { stopped = true; };
  SIGNALS.forEach(x => process.on(x, stop));
  let stage;
  try {
    stage = fs.mkdtempSync(path.join(cache, '.install-'));
    const env = { ...process.env };
    delete env.TAR_OPTIONS;
    const { status, signal } = await run('tar', ['-xzf', '-', '-C', stage], { env, stdio: ['pipe', 'inherit', 'inherit'] }, archive);
    if (signal || stopped) throw Error('stopped');
    if (status) throw Error(`The engine cannot be unpacked in ${cache}`);
    await written(stage, () => stopped);
    // A signal that came during a step without a pause is delivered here.
    await new Promise(setImmediate);
    if (stopped) throw Error('stopped');
    try {
      fs.renameSync(stage, root);
    } catch (error) {
      if (!['EEXIST', 'ENOTEMPTY'].includes(error.code)) throw error;
    }
  } finally {
    if (stage) fs.rmSync(stage, { recursive: true, force: true });
    SIGNALS.forEach(x => process.off(x, stop));
  }
  return root;
}

// If the program ends in a way that it never does, although all unpacked files are intact.
function damaged(root, why) {
  return Error(`${why}. The engine in ${root} may be damaged. If this happens again, remove that folder, and the next command unpacks and compiles it anew.`);
}

async function main(args) {
  if (args.length === 1 && ['--version', '-V'].includes(args[0])) {
    console.log('hence ' + version);
    return;
  }
  // Only an answer of the program makes this 0. Node itself would end with 0 as soon as nothing is left to do.
  process.exitCode = 1;
  const root = await engine();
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
  // Descriptor 3 is for `answered` in scripts/hence.py. Without it an empty file in the engine would end with 0, as if everything were verified.
  env.HENCE_ANSWER = '3';
  const { status, signal, answer, interrupted } = await run(python, ['-E', '-s', '-B', path.join(root, 'scripts/hence.py'), ...args],
    { env, stdio: ['inherit', 'inherit', 'inherit', 'pipe'] }).catch(error => { throw damaged(root, error.message); });
  if (interrupted && (signal === 'SIGINT' || status === 130)) process.kill(process.pid, 'SIGINT');  // a shell ends a loop only if the signal ends this process too
  else if (signal) {
    // The code that a shell shows. Node outlives some signals that it sends to itself, and with SIGUSR1 it starts its debugger.
    console.error(`hence: ${signal} has ended the command`);
    process.exitCode = 128 + os.constants.signals[signal];
  } else if (answer !== `answered ${status}`) throw damaged(root, 'The command ended without an answer');
  else process.exitCode = status;
}

main(process.argv.slice(2)).catch(error => {
  console.error('hence: ' + error.message);
  process.exitCode = error.message === 'stopped' ? 130 : 1;
});
