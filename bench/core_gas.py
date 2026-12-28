"""Where the gas goes: play one history with several images in the same world and split the price of every call.

    python3 -B bench/core_gas.py pool now=tree:. before=tree:../other best=references
    python3 -B bench/core_gas.py pool new=FILE.hex alpha=git:v0.1.0-alpha.3:bench/results/three_pool/pool.creation.hex
    python3 -B bench/core_gas.py examples/auto/Treasury.hence now=tree:. old=DIR
    python3 -B bench/core_gas.py examples/auto now=tree:. before=tree:../other
    python3 -B bench/core_gas.py token now=tree:. --detail --out token.json

The first argument is a workload: pool, pool-busy (nearly only quotes and trades), exchange, token, token-positive, allocation, or the path of a specification that
calls no other contract. The last kind gets a history that is searched with the first image and then played by all.
A folder stands for all specifications in it and gives one row for each. Those that an image cannot be made of are named.

An image is NAME=PLACE. PLACE is a file with creation code in hex, a package, `git:REVISION:PATH`, or `tree:DIR`, which
compiles the source with the compiler of that worktree and proves nothing (options of the compiler may follow), or `each:DIR`, where the package
of examples/auto/Claim.hence is DIR/examples/auto/Claim. The result is kept until the compiler
or the source changes. `references` takes the builds of solc, Solar and Lithe: the table shows the one whose calls
cost least together, and next to it the least that any of them pays for each call. For the path of a specification they are
in bench/core/NAME/VARIANT, and only those count that answer every call like the first image.

The first image is the measure. Other images may answer differently, for example an older version that rounds in another
way. Nothing stops then, and the report says which calls differ and in what. Prices are those of the receipts. This
tool verifies nothing: for published numbers use bench/core_packages.py.

With --detail and --out, each call's `accesses` gives the program counters of reads, writes and external calls
in the outer frame, in execution order. Slot numbers are hex. Only SLOAD is marked cold or warm.

The parts of a price, only for the frames of the contract itself:
  sload, sstore    reads and writes of the storage, cold access included
  hash, log, lock  KECCAK256, events, TLOAD and TSTORE
  memory           growth of the memory
  call             CALL itself, without what the called contract uses
  arith            ADD, MUL, DIV, comparisons and so on
  stack            PUSH, DUP, SWAP, POP
  move             MLOAD, MSTORE, copies, CALLDATALOAD and the like
  jump             JUMP, JUMPI, JUMPDEST
and besides them: outside (all that other contracts use), base (21000 and the calldata), refund.
"""
import argparse
from collections import Counter, defaultdict
from concurrent.futures import ProcessPoolExecutor
from functools import partial
import hashlib
import json
from multiprocessing import get_context
from pathlib import Path
import random
import subprocess
import sys
from http.client import HTTPException
from tempfile import NamedTemporaryFile, TemporaryDirectory
from unittest import mock

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT / "bench"), str(ROOT / "untrusted")]
STORE = ROOT / ".work/gas"
PROTOCOLS = {"pool": "ThreePool", "pool-busy": "ThreePool", "exchange": "Exchange"}       # with the names of their references
SOURCES = {"pool": "examples/core/ThreePool.hence", "pool-busy": "examples/core/ThreePool.hence", "exchange": "examples/core/uniswap/Exchange.hence", "token": "examples/fixed/Token.hence",
           "token-positive": "examples/fixed/Token.hence", "allocation": "examples/auto/Allocation.hence"}
OWN = "sload", "sstore", "hash", "log", "lock", "memory", "call", "arith", "stack", "move", "jump"
PARTS = *OWN, "outside", "base", "refund"
MOST = 12_000_000

STACK = {"POP", *(f"PUSH{i}" for i in range(33)), *(f"{x}{i}" for x in ("DUP", "SWAP") for i in range(1, 17))}
MOVE = {"MLOAD", "MSTORE", "MSTORE8", "CALLDATALOAD", "CALLDATACOPY", "CODECOPY", "RETURNDATACOPY", "MCOPY", "CALLDATASIZE",
        "RETURNDATASIZE", "RETURN", "REVERT", "STOP"}
JUMP = {"JUMP", "JUMPI", "JUMPDEST"}
CALLS = {"CALL", "STATICCALL", "DELEGATECALL", "CALLCODE", "CREATE", "CREATE2"}
KIND = {"SLOAD": "sload", "SSTORE": "sstore", "KECCAK256": "hash", "SHA3": "hash", "TLOAD": "lock", "TSTORE": "lock",
        **{f"LOG{i}": "log" for i in range(5)}, **dict.fromkeys(STACK, "stack"), **dict.fromkeys(MOVE, "move"), **dict.fromkeys(JUMP, "jump")}


# ---- Prices

def growth(op, cost, stack):
    """The part of a price that pays for new memory."""
    def lines(depth):
        return (int(stack[-depth], 16) + 31) // 32
    if op in ("MLOAD", "MSTORE", "MSTORE8"):
        return cost - 3
    if op in ("CALLDATACOPY", "CODECOPY", "RETURNDATACOPY", "MCOPY"):
        return cost - 3 - 3 * lines(3)
    if op in ("KECCAK256", "SHA3"):
        return cost - 30 - 6 * lines(2)
    if op[:3] == "LOG":
        return cost - 375 * (1 + int(op[3])) - 8 * int(stack[-2], 16)
    return cost if op in ("RETURN", "REVERT") else 0


def split(steps, target, own, base, paid):
    """The parts of one transaction to TARGET, how often each storage slot was read and written, and at what price."""
    parts, slots = Counter(base=base), defaultdict(lambda: [0, 0, 0, 0])
    frames, spent = [target.lower()], [0]   # of the open frames: their address and what they have used
    waiting = []                            # the calls that opened them: gas before the call
    for i, step in enumerate(steps):
        op, depth, stack = step["op"], step["depth"], step.get("stack") or []
        after = steps[i + 1] if i + 1 < len(steps) else None
        mine = frames[-1] in own
        if op in CALLS and after and after["depth"] > depth:
            where = after_address(op, stack)
            waiting.append((step["gas"], mine))
            frames.append(where or frames[-1])
            spent.append(0)
            continue
        cost = step["gas"] - after["gas"] if after and after["depth"] == depth else step["gasCost"]
        spent[-1] += cost
        if not mine:
            parts["outside"] += cost
        elif op in CALLS:
            parts["call"] += cost
        else:
            grown = growth(op, cost, stack)
            parts["memory"] += grown
            parts[KIND.get(op, "arith")] += cost - grown
            if op in ("SLOAD", "SSTORE"):
                row = slots[int(stack[-1], 16)]
                row[op == "SSTORE"] += 1
                row[2 + (op == "SSTORE")] += cost
        if after and after["depth"] < depth:
            for _ in range(depth - after["depth"]):
                before, caller = waiting.pop()
                frames.pop()
                inner = spent.pop()
                total = before - after["gas"]
                spent[-1] += total
                parts["call" if caller else "outside"] += total - inner
    parts["refund"] = paid - sum(parts.values())
    if parts["refund"] > 0 or parts["refund"] % 100 and -5 * parts["refund"] < paid:
        # Refunds are multiples of 100 unless a fifth of the whole price limits them.
        raise AssertionError(f"the parts of a price do not add up: {dict(parts)}")
    return {k: parts[k] for k in PARTS}, dict(slots)


def after_address(op, stack):
    """The code that runs in the new frame belongs to this contract. None for a creation."""
    if op in ("CALL", "STATICCALL", "CALLCODE"):
        return "0x" + stack[-2][2:].rjust(40, "0")[-40:].lower()
    return "created" if op.startswith("CREATE") else None


def accesses(steps):
    """Keep internal jumps in the same trace. Never attribute a callee's slots to its caller."""
    found = []
    for i, step in enumerate(steps):
        op = step["op"]
        if step["depth"] != steps[0]["depth"]:
            continue
        if op in CALLS:
            found.append(dict(pc=step["pc"], op=op))
        elif op in ("SLOAD", "SSTORE", "TLOAD", "TSTORE") and step.get("stack"):
            row = dict(pc=step["pc"], op=op, slot=hex(int(step["stack"][-1], 16)))
            if op == "SLOAD" and i+1 < len(steps) and steps[i+1]["depth"] == step["depth"]:
                cost = step["gas"] - steps[i+1]["gas"]
                if cost in (100, 2100):
                    row["cold"] = cost == 2100
            found.append(row)
    return found


def unchanged(rpc, receipt, target, steps):
    """Classify successful top-level stores in the single-transaction blocks of the local benchmark.

    Stop if a nested frame could also have written the target. Its writes
    may have reverted, even when the outer call succeeded.
    """
    if receipt["status"] != "0x1" or int(receipt.get("transactionIndex", "0x0"), 16):
        return None
    addresses = [target.lower()]
    updates = defaultdict(list)
    for i, step in enumerate(steps):
        depth = step["depth"] - steps[0]["depth"]
        del addresses[depth+1:]
        if depth == len(addresses):
            call = steps[i-1]
            if call["op"] in ("CALL", "STATICCALL"):
                addresses.append(after_address(call["op"], call["stack"]))
            elif call["op"].startswith("CREATE"):
                addresses.append("created")
            else:  # DELEGATECALL and CALLCODE keep the storage address
                addresses.append(addresses[-1])
        if step["op"] != "SSTORE" or addresses[-1] != addresses[0]:
            continue
        if depth:
            return None
        value, slot = step["stack"][-2:]
        updates[int(slot, 16)].append(int(value, 16))
    block = int(receipt["blockNumber"], 16)
    same, restored = {}, {}
    for slot, values in updates.items():
        def read(height):
            return int(rpc.call("eth_getStorageAt", target, hex(slot), hex(height)), 16)
        initial = read(block - 1)
        if read(block) != values[-1]:
            return None
        equal = sum(a == b for a, b in zip([initial, *values], values))
        if equal:
            same[hex(slot)] = equal
        if values[-1] == initial and equal < len(values):
            restored[hex(slot)] = len(values) - equal
    return dict(stores=sum(map(len, updates.values())), same=same, restored=restored)


def look(rpc, receipt, target, own, data, trace):
    from run import intrinsic
    if not trace:
        return None, {}, {}
    steps = rpc.call("debug_traceTransaction", receipt["transactionHash"], {"disableMemory": True, "disableStorage": True})["structLogs"]
    parts, slots = split(steps, target, own, intrinsic(data), int(receipt["gasUsed"], 16))
    extra = {"writes": unchanged(rpc, receipt, target, steps), "accesses": accesses(steps)} if trace == "writes" else {}
    return parts, slots, extra


def creation(data, paid, runtime):
    """The price of a deployment. `rest` is what the constructor does, storage included."""
    from run import intrinsic
    deposit, words = 200 * len(runtime), 2 * ((len(data) + 31) // 32)
    return dict(code=deposit, base=intrinsic(data) + 32_000 + words, rest=paid - deposit - intrinsic(data) - 32_000 - words, size=len(runtime))


# ---- Histories

def tolerant(rpc, workload, init, trace):
    """The histories of bench/core_pools.py for any image, also one that answers in another way."""
    import core_pools
    from run import isolated

    class Trial(core_pools.Trial):
        def __init__(self, *args):
            super().__init__(*args)
            self.calls, self.notes, self.names_, self.setup, self.bare = [], [], [], 0, False

        def image(self, *args):
            return self.creation if self.bare else super().image(*args)

        def watch(self, to, signature, *args):
            super().watch(to, signature, *args)
            people = dict(zip(self.users, ("alice", "bob", "carol")))
            self.names_.append(f"{signature.split('(')[0]}({', '.join(people.get(x, x[:6] if isinstance(x, str) else str(x)) for x in args)}) of {to[:6]}")

        def ready(self, market, factory, token):
            """The original market and that of the alpha learn their token in a call after the creation."""
            if self.read(market, "tokenAddress()") == (True, "0x" + core_pools.words(token)):
                return
            self.rpc.call("anvil_setBalance", factory, hex(10**20))
            self.rpc.call("anvil_impersonateAccount", factory)
            data = self.data("setup(address)", token)
            receipt = self.rpc.send({"from": factory, "to": market, "data": data, "gas": hex(MOST)})
            self.rpc.call("anvil_stopImpersonatingAccount", factory)
            core_pools.need(receipt["status"] == "0x1", "setup reverts")
            self.setup = int(receipt["gasUsed"], 16)

        def act(self, tag, to, signature, *args, ok=True, **how):
            data = self.data(signature, *args)
            receipt = self.send(to, data, **how)
            done = receipt["status"] == "0x1"
            if done != ok:
                self.notes.append(f"{tag} {'succeeds' if done else 'reverts'}")
            parts, slots, extra = look(self.rpc, receipt, to, self.images, bytes.fromhex(data[2:]), trace)
            output = self.rpc.call("debug_traceTransaction", receipt["transactionHash"], {"tracer": "callTracer"}).get("output", "0x")
            logs = [(x["address"], x["topics"], x["data"]) for x in receipt["logs"]]
            state = [self.rpc.query(tx) for tx in self.watched] if trace else None
            self.calls.append(dict(tag=tag, ok=done, gas=int(receipt["gasUsed"], 16), parts=parts, slots=slots, **extra, output=output, logs=logs, state=state))
            return output

        def deploy(self, *args):
            data = "0x" + self.image(*args).hex()
            self.bare = not self.rpc.query({"from": self.users[0], "data": data, "gas": hex(MOST)})[0]
            address = super().deploy(*args)
            code = bytes.fromhex(self.rpc.call("eth_getCode", address, "latest")[2:])
            self.birth = creation(self.image(*args), self.gas["deployment"], code)
            return address

    trial = Trial(rpc, init)

    def doubt(fine, text):
        if not fine:
            trial.notes.append(text)

    history = core_pools.busy if workload == "pool-busy" else core_pools.HISTORIES[workload][0]
    code = core_pools.world()
    with isolated(rpc), mock.patch.object(core_pools, "need", doubt):
        history(trial, code)
    return dict(deployment=trial.gas["deployment"], birth=trial.birth, setup=trial.setup, calls=trial.calls, notes=trial.notes, watched=trial.names_)


def replayed(rpc, init, args, steps, trace):
    """A list of (tag, transaction without a target) for a contract that calls no other. The blocks have the same times for every
    image, one second apart, so an answer that depends on the time is no difference."""
    from run import isolated
    with isolated(rpc):
        sender = rpc.call("eth_accounts")[0]
        rpc.call("evm_setNextBlockTimestamp", hex(START + 1000))
        receipt = rpc.send({"from": sender, "data": "0x" + (init + args).hex(), "gas": hex(MOST)})
        if receipt["status"] != "0x1":
            return dict(deployment=None, notes=["the deployment reverts"], calls=[])
        target, paid = receipt["contractAddress"].lower(), int(receipt["gasUsed"], 16)
        code = bytes.fromhex(rpc.call("eth_getCode", target, "latest")[2:])
        calls = []
        for i, (tag, tx) in enumerate(steps, 1):
            tx = dict(tx, to=target, gas=hex(MOST))
            _, output = rpc.query(tx)
            rpc.call("evm_setNextBlockTimestamp", hex(START + 1000 + i))
            receipt = rpc.send(tx)
            parts, slots, extra = look(rpc, receipt, target, [target], bytes.fromhex(tx["data"][2:]), trace)
            calls.append(dict(tag=tag, ok=receipt["status"] == "0x1", gas=int(receipt["gasUsed"], 16), parts=parts, slots=slots, **extra, output=output,
                              logs=[("self", x["topics"], x["data"]) for x in receipt["logs"]], state=None))
        return dict(deployment=paid, birth=creation(init + args, paid, code), setup=0, calls=calls, notes=[])


def local(rpc, workload):
    """The calls of bench/core_local.py, taken from a run of the first reference, which its model has checked."""
    import core_local
    name = "Allocation" if workload == "allocation" else "Token"
    history = core_local.allocation if workload == "allocation" else partial(core_local.token, zero=workload == "token")
    from run import isolated
    with isolated(rpc):
        (init, runtime), _ = next(iter(core_local.references(name).items()))
        whole, calls, _ = history(rpc, init, runtime)
    names = {rpc.keccak(core_local.signature(e).encode())[:10]: e["name"] for e in core_local.ABI[name]}
    steps = [(f"{i} {names.get(tx['data'][:10], 'invalid')}", {k: tx[k] for k in ("from", "data", "value")}) for i, (tx, *_) in enumerate(calls, 1)]
    return bytes.fromhex(whole[2:])[len(init):], steps


VALUES = 0, 1, 2, 3, 5, 7, 10, 60, 99, 100, 997, 1000, 2500, 5000, 10_000, 10**6, 10**9, 10**12, 10**18, 10**24, 2**128, 2**256 - 1


def word(kind, people, chance):
    """One argument. None if the type has no single word."""
    if kind == "address":
        return int(chance.choice(people), 16)
    if kind == "bool":
        return chance.randrange(2)
    if kind.startswith("uint") or kind.startswith("int"):
        bits = int(kind.lstrip("uint") or 256)
        top = 2 ** (bits - kind.startswith("int"))
        x = chance.choice(VALUES)
        x = x + chance.randrange(-2, 3) if chance.random() < 0.2 else chance.randrange(1, x + 1) if x and chance.random() < 0.5 else x
        return max(x, 0) % top
    return 0 if kind.startswith("bytes") and kind != "bytes" else None


def arguments(inputs, people, chance):
    flat = []
    for item in inputs:
        base, _, rest = item["type"].partition("[")
        count = int(rest[:-1]) if rest else 1
        flat += [word(base, people, chance) for _ in range(count)]
    return None if None in flat else b"".join(x.to_bytes(32, "big") for x in flat)


START = 1_800_000_000        # the time of the first block, for the search of a history and for each of its replays


def searched(rpc, init, abi, seed=1, size=40):
    """A history for any contract without calls to others: each call is one of those that succeed now, if some do, and
    every sixth is refused. The search asks the first image only."""
    from run import isolated
    chance = random.Random(seed)
    people = rpc.call("eth_accounts")[:3]
    born = next((x["inputs"] for x in abi if x["type"] == "constructor"), [])
    methods = [x for x in abi if x["type"] == "function" and arguments(x["inputs"], people, chance) is not None]
    if not methods:
        raise Failed("there is no method to call, so there is no history to play")
    names = {x["name"] + str(i): x["name"] + "(" + ",".join(y["type"] for y in x["inputs"]) + ")" for i, x in enumerate(methods)}
    tags = {k: rpc.keccak(v.encode())[2:10] for k, v in names.items()}
    with isolated(rpc):
        for _ in range(300):
            args = arguments(born, people, chance)
            if args is None:
                return None
            receipt = rpc.send({"from": people[0], "data": "0x" + (init + args).hex(), "gas": hex(MOST)})
            if receipt["status"] == "0x1":
                break
        else:
            return None
        target, steps, used = receipt["contractAddress"], [], Counter()
        for i in range(size):
            want, found = i % 6 != 5, None
            for _ in range(80):
                k = min(chance.sample(range(len(methods)), min(3, len(methods))), key=lambda k: used[k])
                m = methods[k]
                key = m["name"] + str(k)
                pays = m["stateMutability"] == "payable" and chance.random() < 0.7
                tx = {"from": chance.choice(people), "data": "0x" + tags[key] + arguments(m["inputs"], people, chance).hex(),
                      "value": hex(chance.choice(VALUES[1:19]) if pays else 0)}
                ok, _ = rpc.query(dict(tx, to=target, gas=hex(MOST)))
                if ok == want:
                    found = k, tx
                    break
            if found is None:
                continue
            k, tx = found
            used[k] += 1
            rpc.send(dict(tx, to=target, gas=hex(MOST)))
            steps.append((f"{len(steps) + 1} {methods[k]['name']}" + ("" if want else ", refused"), tx))
    return args, steps


# ---- Images

INSIDE = r"""
import dataclasses, functools, inspect, json, sys
from pathlib import Path
sys.path[:0] = ["scripts", "."]
import core
from backend.core import codegen, stock, upgrade
if hasattr(core, "tactics"): core.tactics("compiled")
source = Path(sys.argv[1]); out = Path(sys.argv[2])
version = json.loads(core.specification(source.resolve(), "--version"))
given = {"packing": False, **json.loads(sys.argv[3])}
if "stored" in given: given["stored"] = tuple(tuple(x.split(".")) for x in given["stored"].split("+"))
known = {f.name for f in dataclasses.fields(codegen.Options)}
early = {k: v for k, v in given.items() if k not in known}      # what the lowering of the specification takes
above = {k: v for k, v in early.items() if k in inspect.signature(upgrade.lower).parameters}
stock.lower = functools.partial(stock.lower, **{k: v for k, v in early.items() if k not in above})
program, places = upgrade.lower(version, None, **above)
x = codegen.compile(program, codegen.Options(**{k: v for k, v in given.items() if k in known}), places=places, library={})
(out / "creation.hex").write_text("0x" + x.creation.hex() + "\n")
(out / "runtime.hex").write_text("0x" + x.runtime.hex() + "\n")
(out / "hints.json").write_text(json.dumps(x.hints) + "\n")
(out / "abi.json").write_text(core.interface(source))
"""


FAULT = "this tool fails"


class Failed(Exception):
    pass


def compiled(tree, source):
    """The package of SOURCE that the compiler in TREE makes, without a proof, from the store if nothing has changed.
    Options of the compiler or of the lowering may follow the folder, as in `../other,packing=true,wide_roots=true`. With
    `stored="shares.shares+token.token"` these fields, each with its table, do not stand in the code."""
    tree, *options = str(tree).split(",")
    tree, options = Path(tree).resolve(), json.dumps({k: json.loads(v) for k, v in (x.split("=", 1) for x in options)}, sort_keys=True)
    path = Path(source) if Path(source).is_absolute() else tree / source
    digest = hashlib.sha256(INSIDE.encode())
    folder = path.parent
    for file in [*sorted(tree.glob("backend/**/*.py")), *sorted(tree.glob("scripts/core*")), *sorted(tree.glob("Hence/Core/**/*.lean")),
                 *sorted(folder.rglob("*.hence"))]:
        if file.is_file():
            digest.update(str(file.relative_to(tree) if file.is_relative_to(tree) else file).encode() + b"\0" + file.read_bytes())
    digest.update(f"{path} {options}".encode())
    out = STORE / "images" / f"{path.stem}-{digest.hexdigest()[:16]}"
    if not out.exists():
        out.parent.mkdir(parents=True, exist_ok=True)
        # Others may compile the same at this moment, so the folder appears only when it is complete.
        with TemporaryDirectory(dir=out.parent, prefix=".new-") as tmp:
            made = Path(tmp) / "package"
            made.mkdir()
            done = subprocess.run([sys.executable, "-B", "-c", INSIDE, str(path), str(made), options], cwd=tree, capture_output=True, text=True)
            if done.returncode:
                raise Failed(f"{source} does not compile in {tree}: {done.stderr.strip()[-300:]}")
            try:
                made.rename(out)
            except OSError:
                if not out.exists():
                    raise
    return out


def image(place, source):
    """(creation code, folder of the package or None)."""
    if place.startswith("git:"):
        _, revision, path = place.split(":", 2)
        text = subprocess.run(["git", "show", f"{revision}:{path}"], cwd=ROOT, check=True, capture_output=True, text=True).stdout
        return bytes.fromhex(text.strip().removeprefix("0x")), None
    path = compiled(place[5:], source) if place.startswith("tree:") else Path(place[5:]) / Path(source).with_suffix("") if place.startswith("each:") else Path(place)
    file = path / "creation.hex" if path.is_dir() else path
    if not file.is_file():
        raise Failed(f"there is no {place}" + (f" for {Path(source).stem}" if place.startswith("each:") else ""))
    return bytes.fromhex(file.read_text().strip().removeprefix("0x")), file.parent


def references(workload):
    """Every distinct build of the hand-written sources: {creation code: label}."""
    import core_local
    import core_pools
    if workload in PROTOCOLS:
        return {init: labels[0] for init, labels in core_pools.references(PROTOCOLS[workload])[0]}
    if workload not in SOURCES:
        return written(Path(workload).stem)
    return {init: labels[0] for (init, _), labels in core_local.references("Allocation" if workload == "allocation" else "Token").items()}


def written(name):
    """The builds of bench/core/NAME/VARIANT/NAME.sol, with the name of the folder in small letters."""
    from itertools import islice
    import run
    images, tags = {}, []
    for file in sorted((ROOT / "bench/core").glob(f"{name.lower()}/*/{name}.sol")):
        # The last build is that of Lithe, which not every variant has.
        for setting, (init, _, found) in islice(run.toolchain.builds(name, file.parent), None if file.with_suffix(".lithe").exists() else 16):
            images.setdefault(bytes.fromhex(init), f"{setting}/{file.parent.name}")
            tags.append(found)
    if not images:
        raise Failed(f"there are no references for {name}")
    if any(x != tags[0] for x in tags):
        raise Failed(f"the references for {name} have different methods")
    return images


# ---- Measurement

def play(job, tries=3):
    """One image in a node of its own. On a full machine the node may answer too late, then a new one starts over."""
    try:
        return played(job)
    except (OSError, HTTPException):
        if tries == 1:
            raise
        return play(job, tries - 1)


def played(job):
    workload, init, plan, trace = job
    import run
    run.toolchain.activate()
    with run.chain.anvil("--steps-tracing", *([] if workload in PROTOCOLS else ["--timestamp", str(START)])) as rpc:
        run.check_gas_schedule(rpc)
        if workload in PROTOCOLS:
            return tolerant(rpc, workload, init, trace)
        return replayed(rpc, init, *plan, trace)


def told(r):
    """What the calls of a run answer, in short."""
    return hashlib.sha256(json.dumps([(c["ok"], c["output"], c["logs"]) for c in r["calls"]]).encode()).hexdigest()


def kept(workload, builds, plan, pool):
    """The prices of all references, which only change with their sources, the history or the tools."""
    files = [*sorted((ROOT / "bench/core").rglob("*.*")), ROOT / "bench/core_pools.py", ROOT / "bench/core_local.py", Path(__file__), ROOT / "bench/toolchain.py"]
    digest = hashlib.sha256(b"".join(x.read_bytes() for x in files if x.is_file()) + workload.encode()
                            + (b"" if workload in PROTOCOLS or workload in SOURCES else json.dumps(plan, default=bytes.hex).encode())).hexdigest()[:16]
    file = STORE / "references" / f"{Path(workload).stem}-{digest}.json"
    if not file.exists():
        runs = list(pool.map(play, [(workload, init, plan, False) for init in builds]))
        rows = {label: dict(creation=init.hex(), deployment=r["deployment"], calls=[(c["tag"], c["gas"]) for c in r["calls"]], notes=r.get("notes"), told=told(r))
                for (init, label), r in zip(builds.items(), runs)}
        file.parent.mkdir(parents=True, exist_ok=True)
        with NamedTemporaryFile("w", dir=file.parent, delete=False) as made:
            made.write(json.dumps(rows))
        Path(made.name).replace(file)
    return json.loads(file.read_text())


def measure(workload, places, jobs=3, writes=False):
    """The runs of all images, in their order, and what the references pay at least."""
    import run
    run.toolchain.activate()
    source = SOURCES.get(workload, workload)
    with ProcessPoolExecutor(jobs, mp_context=get_context("fork")) as pool:
        given = {name: image(place, source) for name, place in places.items() if place != "references"}
        plan = None
        if workload not in PROTOCOLS:
            with run.chain.anvil("--timestamp", str(START)) as rpc:
                if workload in SOURCES:
                    plan = local(rpc, workload)
                else:
                    first, folder = next(iter(given.values()))
                    abi = json.loads(((folder if folder and (folder / "abi.json").exists() else compiled(".", source)) / "abi.json").read_text())
                    plan = searched(rpc, first, abi)
                    if plan is None:
                        raise Failed("no arguments were found with which the constructor succeeds")
        least, order = None, []
        for name, place in places.items():
            if place == "references":
                rows = kept(workload, references(workload), plan, pool)
                if workload not in PROTOCOLS and workload not in SOURCES:
                    # The history was made for the first image, so a reference counts only if it answers all of it in the same way.
                    want = told(play((workload, first, plan, False)))
                    other = [x for x in rows if rows[x]["told"] != want]
                    rows = {x: r for x, r in rows.items() if x not in other}
                    if other:
                        print(f"{len(other)} references answer in another way and don't count: {', '.join(other)}", file=sys.stderr)
                    if not rows:
                        raise Failed("no reference answers like the first image")
                best = min(rows, key=lambda x: sum(gas for _, gas in rows[x]["calls"]))
                small = min(rows, key=lambda x: rows[x]["deployment"])
                least = dict(deployment=rows[small]["deployment"], build=small,
                             calls={tag: min(dict(map(tuple, r["calls"]))[tag] for r in rows.values()) for tag, _ in rows[best]["calls"]})
                order.append((f"{name} ({best})", bytes.fromhex(rows[best]["creation"])))
            else:
                order.append((name, given[name][0]))
        runs = list(pool.map(play, [(workload, init, plan, "writes" if writes else True) for _, init in order]))
    return {name: r for (name, _), r in zip(order, runs)}, least


def differences(first, other):
    """In what the calls of two runs differ, in one line for each."""
    def shown(x):
        return str(int(x[1], 16)) if x[0] and len(x[1]) == 66 else "refused" if not x[0] else x[1]
    rows, known = [], {}
    for a, b in zip(first["calls"], other["calls"]):
        found = []
        if a["ok"] != b["ok"]:
            found.append("succeeds" if b["ok"] else "reverts")
        elif a["output"] != b["output"]:
            x, y = ([int(z[i:i + 64], 16) for i in range(2, len(z) - 63, 64)] for z in (a["output"], b["output"]))
            found.append("another answer" if not a["ok"] or len(x) != len(y) or not x else f"answers {y[0]} and not {x[0]}" if len(x) == 1 else "another answer")
        if a["logs"] != b["logs"]:
            names = [x[1][:1] for x in a["logs"]], [x[1][:1] for x in b["logs"]]
            found.append("other numbers in events" if names[0] == names[1] else "other events")
        for name, x, y in zip(first.get("watched") or [], a["state"] or [], b["state"] or []):
            # A difference stays in all later states, so only a new one counts.
            apart = int(y[1], 16) - int(x[1], 16) if x[0] and y[0] and len(x[1]) == len(y[1]) == 66 else None if x == y else (x, y)
            if apart != known.get(name, 0) and apart is not None:
                found.append(f"{name} is {shown(y)} and not {shown(x)}")
                known[name] = apart
        if found:
            rows.append(f"{a['tag']}: {', '.join(found)}")
    return rows


# ---- Tables

def total(run):
    return sum(c["gas"] for c in run["calls"])


def number(x):
    return f"{x:,}" if x is not None else "–"


def grid(head, rows):
    lines = ["| " + " | ".join(head) + " |", "| --- |" + " ---: |" * (len(head) - 1)]
    return "\n".join(lines + ["| " + " | ".join(row) + " |" for row in rows]) + "\n"


def calls(runs, least):
    """The price of each call with each image."""
    names = list(runs)
    head = ["Call", *names, *(["least of all references"] if least else []), *(f"{names[0]} − {x}" for x in names[1:])]
    rows = []

    def row(tag, prices, extra):
        rows.append([tag, *map(number, prices), *([number(extra)] if least else []),
                     *(f"{prices[0] - x:+,}" if x is not None and prices[0] is not None else "–" for x in prices[1:])])
    row("deployment", [r["deployment"] for r in runs.values()], least and least["deployment"])
    if any(r.get("setup") for r in runs.values()):
        row("deployment with setup", [r["deployment"] + r["setup"] for r in runs.values()], least and least["deployment"])
    for i, c in enumerate(runs[names[0]]["calls"]):
        row(c["tag"] + ("" if c["ok"] else ", refused"), [r["calls"][i]["gas"] if i < len(r["calls"]) else None for r in runs.values()],
            least and least["calls"].get(c["tag"]))
    row("**all calls**", [total(r) for r in runs.values()], least and sum(least["calls"].values()))
    return grid(head, rows)


def causes(runs):
    """The parts of the calls together, and the differences to the first image."""
    names = list(runs)
    sums = {name: Counter() for name in names}
    for name, run in runs.items():
        for c in run["calls"]:
            sums[name].update(c["parts"])
    rows = [[part, *(number(sums[x][part]) for x in names), *(f"{sums[names[0]][part] - sums[x][part]:+,}" for x in names[1:])] for part in PARTS
            if any(sums[x][part] for x in names)]
    rows.append(["**together**", *(number(total(r)) for r in runs.values()), *(f"{total(runs[names[0]]) - total(runs[x]):+,}" for x in names[1:])])
    # Every image pays the 21,000 and the calldata, so a difference looks small beside the whole price.
    own = {x: total(r) - sums[x]["base"] for x, r in runs.items()}
    share = lambda x: f" ({100 * (own[names[0]] / own[x] - 1):+.1f} %)" if own[x] else ""
    rows.append(["**without base**", *(number(own[x]) for x in names), *(f"{own[names[0]] - own[x]:+,}{share(x)}" for x in names[1:])])
    text = grid(["Cause", *names, *(f"{names[0]} − {x}" for x in names[1:])], rows)
    born = {x: r["birth"] for x, r in runs.items() if r.get("birth")}
    return text + "\n" + grid(["Deployment", *born], [[k, *(number(b[k]) for b in born.values())] for k in ("size", "code", "base", "rest")])


def detail(runs, name):
    """Where each call of the first image pays more than NAME."""
    first = next(iter(runs))
    head = ["Call", "difference", *PARTS, "slots read", "slots written"]
    rows = []
    for a, b in zip(runs[first]["calls"], runs[name]["calls"]):
        touched = ["{}/{}".format(*(sum(1 for r in c["slots"].values() if r[k]) for c in (a, b))) for k in (0, 1)]
        rows.append([a["tag"], f"{a['gas'] - b['gas']:+,}", *(f"{a['parts'][p] - b['parts'][p]:+,}" if a["parts"][p] != b["parts"][p] else "0" for p in PARTS), *touched])
    return grid(head, rows)


def many(folder, places, jobs, part=(1, 1)):
    """One row for each specification in FOLDER, or in every N-th of them for the part K of N, and the same as numbers."""
    names, rows, missing, apart = list(places), [], [], []
    sums = {x: Counter() for x in names}
    files = sorted(str(x) for x in Path(folder).rglob("*.hence"))[part[0]-1::part[1]]
    with ProcessPoolExecutor(jobs, mp_context=get_context("fork")) as pool:
        jobs = {file: pool.submit(attempt, file, places) for file in files}
        for file, job in jobs.items():
            runs = job.result()
            if isinstance(runs, str) or any(r["deployment"] is None for r in runs.values()):
                missing.append(f"{file}: {runs if isinstance(runs, str) else 'a deployment reverts'}")
                continue
            first = runs[names[0]]
            rows.append([Path(file).stem, str(len(first["calls"])), *(number(runs[x]["birth"]["size"]) for x in names), *(number(runs[x]["deployment"]) for x in names),
                         *(number(total(runs[x])) for x in names), *(f"{total(first) - total(runs[x]):+,}" for x in names[1:])])
            found = {x: differences(first, runs[x]) for x in names[1:]}
            if any(found.values()):
                rows[-1][0] += " *"
                apart += [f"{Path(file).stem}, {x}: {len(rows_)} calls, first {rows_[0]}" for x, rows_ in found.items() if rows_]
                continue
            for x in names:
                sums[x].update(deployment=runs[x]["deployment"], calls=total(runs[x]), size=runs[x]["birth"]["size"])
                for c in runs[x]["calls"]:
                    sums[x].update(c["parts"])
    rows.append(["**together**", "", *(number(sums[x][k]) for k in ("size", "deployment", "calls") for x in names),
                 *(f"{sums[names[0]]['calls'] - sums[x]['calls']:+,}" for x in names[1:])])
    head = ["Source", "calls", *(f"{x} bytes" for x in names), *(f"{x} deployment" for x in names), *(f"{x} calls" for x in names), *(f"{names[0]} − {x}" for x in names[1:])]
    parts = [[k, *(number(sums[x][k]) for x in names), *(f"{sums[names[0]][k] - sums[x][k]:+,}" for x in names[1:])] for k in PARTS if any(sums[x][k] for x in names)]
    text = grid(head, rows) + "\n" + grid(["Cause", *names, *(f"{names[0]} − {x}" for x in names[1:])], parts)
    if apart:
        text += "\n* Other behaviour, so left out of the sums:\n" + "\n".join("- " + x for x in apart) + "\n"
    text += "\nNot measured:\n" + "\n".join("- " + x for x in missing) + "\n" if missing else ""
    return text, dict(files=files, sums={x: dict(sums[x]) for x in names}, other=apart, missing=missing)


def attempt(file, places):
    """One source that cannot be measured is named with the reason, and the others are measured all the same."""
    try:
        return measure(file, places, 1)[0]
    except Failed as exc:
        return " ".join(str(exc).split())[-250:]
    except Exception as exc:
        return " ".join(f"{FAULT}, {type(exc).__name__}: {exc}".split())[:250]


def fields(run, folder):
    """What each storage slot costs in the whole history, with the names of the compiler if it says them."""
    rows = defaultdict(lambda: [0, 0, 0, 0])
    for c in run["calls"]:
        for slot, row in c["slots"].items():
            rows[int(slot)] = [x + y for x, y in zip(rows[int(slot)], row)]
    return {hex(k) if k < 2**64 else hex(k)[:10] + "…" + hex(k)[-4:]: v for k, v in sorted(rows.items(), key=lambda x: -x[1][2] - x[1][3])}


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("workload")
    parser.add_argument("images", nargs="+", metavar="NAME=PLACE")
    parser.add_argument("--out", type=Path, help="write everything that was measured to this file")
    parser.add_argument("--detail", action="store_true", help="also per-call costs, slot totals and writes leaving storage unchanged")
    parser.add_argument("--jobs", type=int, default=3)
    parser.add_argument("--part", default="1/1", metavar="K/N", help="of a folder only every N-th source, beginning with the K-th")
    args = parser.parse_args()
    if not all("=" in x for x in args.images):
        parser.error("name every image: NAME=PLACE")
    places = dict(x.split("=", 1) for x in args.images)
    if next(iter(places.values())) == "references":
        parser.error("the first image is the measure and cannot be the references")
    if Path(args.workload).is_dir():
        part = tuple(map(int, args.part.split("/")))
        if len(part) != 2 or not 1 <= part[0] <= part[1]:
            parser.error("a part is K/N with K from 1 to N")
        text, found = many(args.workload, places, args.jobs, part)
        print(f"## {args.workload}" + (f", part {args.part}" if part[1] > 1 else "") + f"\n\n{text}")
        if args.out:
            args.out.write_text(json.dumps(dict(workload=args.workload, part=part, places=places, **found)) + "\n")
        if any(f": {FAULT}" in x for x in found["missing"]):
            raise SystemExit("the tool fails on a source that it should measure or refuse, see above")
        return
    try:
        runs, least = measure(args.workload, places, args.jobs, writes=args.detail)
    except Failed as exc:
        raise SystemExit(str(exc)) from exc
    names = list(runs)
    print(f"## {args.workload}\n\n{calls(runs, least)}\n{causes(runs)}")
    if args.detail:
        for name in names[1:]:
            print(f"{names[0]} − {name}\n\n{detail(runs, name)}")
        for name, r in runs.items():
            print(f"Storage of {name}: slot: reads, writes, gas of reads, gas of writes\n")
            print("\n".join(f"  {k}: {', '.join(map(str, v))}" for k, v in fields(r, None).items()) + "\n")
            rows, skipped = [], []
            for c in r["calls"]:
                if not c["ok"]:
                    continue
                w = c["writes"]
                if w is None:
                    skipped.append(c["tag"])
                    continue
                same, restored = sum(w["same"].values()), sum(w["restored"].values())
                if same or restored:
                    rows.append([c["tag"], str(w["stores"]), str(same), str(restored)])
            if rows:
                print(f"Unchanged storage in successful calls to {name} (outer frame)\n")
                print(grid(["Call", "All SSTORE", "Same value", "Changes undone by return"], rows))
            if skipped:
                print(f"Storage changes unclassified for {name} in {', '.join(skipped)}")
    for name in names[1:]:
        if found := differences(runs[names[0]], runs[name]):
            print(f"{name} behaves differently from {names[0]} in {len(found)} calls:\n" + "\n".join("- " + x for x in found) + "\n")
    for name, r in runs.items():
        if r["notes"]:
            print(f"Notes on {name}: {'; '.join(r['notes'][:12])}{' …' if len(r['notes']) > 12 else ''}\n")
    if args.out:
        args.out.write_text(json.dumps(dict(workload=args.workload, places=places, least=least, runs=runs)) + "\n")


if __name__ == "__main__":
    main()
