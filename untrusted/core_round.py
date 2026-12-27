"""Check and replay an independent pair of Core projects. See docs/pair-round.md.

  check SUBMISSION     read the files and the expected results, start nothing
  run SUBMISSION       install the frozen archive, build, verify and replay
  rehearse             do this with the pair in tests/core/round and the archive in dist,
                       and check that a wrong expected result is noticed

SUBMISSION holds SHA256SUMS and one directory for each project, as described in
docs/pair-brief.md. The digests of SHA256SUMS and of the archive come from the
public record. The runner calls the installed `hence`, as the author can do.
untrusted/core_suite.py describes its reports.

The replay deploys the package on a pinned Anvil. Test tokens are the ERC-20 of
OpenZeppelin from experiment/erc20. Nothing here is trusted. A passed replay
supports the theorem and the author's reading of the specification. It proves
neither. The runner cannot tell who wrote the files, or when.
"""
import argparse
from contextlib import contextmanager
import copy
from functools import partial
from hashlib import sha256
import io
import json
import os
from pathlib import Path
import re
import stat
import subprocess
import sys
import tarfile
from tempfile import TemporaryDirectory

import beta_ci
import core_suite
from core_suite import ROOT, Failure, need

sys.path.insert(0, str(ROOT / "experiment/erc20"))
sys.path.insert(0, str(ROOT / "bench"))
import chain
import toolchain

START = 2_000_000_000  # block time of every deployment
LIMIT = core_suite.load()["blockGasLimit"]
WORD = 1 << 256
NAME = r"[A-Za-z_][A-Za-z_0-9]*"
RESERVED = {"this", "zero"}
PROJECT = {"README.md", "properties.md", "scenarios.json", "notes.md"}
STEP = {"sender", "call", "args", "value", "time", "set", "return", "events", "error", "views", "tokens"}


def dump(data):
    return (json.dumps(data, indent=2, sort_keys=True) + "\n").encode()


def sha(data):
    return sha256(data).hexdigest()


def unique(pairs):
    found = dict(pairs)
    need(len(found) == len(pairs), "duplicate JSON key")
    return found


def read(path, limit):
    """The bytes of an ordinary file that is not too long. No links, no pipes."""
    with open(path, "rb", opener=lambda name, flags: os.open(name, flags | os.O_NOFOLLOW | os.O_NONBLOCK)) as f:
        need(stat.S_ISREG(os.fstat(f.fileno()).st_mode), f"not a regular file: {path}")
        data = f.read(limit + 1)
    need(0 < len(data) <= limit, f"empty or oversized file: {path}")
    return data


# ---- Submission

def submission(root, pin=None):
    """Compare the files with SHA256SUMS and read the two that the runner uses."""
    root = root.resolve(strict=True)
    raw = read(root / "SHA256SUMS", 1 << 16)
    need(pin in (None, sha(raw)), "SHA256SUMS differs from the public record")
    listed = {}
    for line in raw.decode().splitlines():
        match = re.fullmatch(r"([0-9a-f]{64}) [ *]([^/\\]+/[^/\\]+)", line)
        need(match and match[2] not in listed, f"unexpected line in SHA256SUMS: {line}")
        listed[match[2]] = match[1]
    folders = [p for p in sorted(root.iterdir()) if p.name != "SHA256SUMS"]
    need(len(folders) == 2 and all(p.is_dir() and not p.is_symlink() for p in folders), "expected two project directories")
    files = {f"{d.name}/{f.name}": f for d in folders for f in d.iterdir()}
    need(files.keys() == listed.keys(), f"SHA256SUMS does not match the files: {sorted(files.keys() ^ listed.keys())}")
    data = {name: read(path, 1 << 24) for name, path in files.items()}
    for name, content in data.items():
        need(sha(content) == listed[name], f"{name} changed after the digests were made")
    projects = {}
    for folder in folders:
        names = {n.split("/")[1] for n in files if n.startswith(folder.name + "/")}
        sources = [n for n in names if n.endswith(".hence")]
        need(PROJECT <= names and len(sources) == 1 and re.fullmatch(NAME + r"\.hence", sources[0]),
             f"{folder.name} needs {', '.join(sorted(PROJECT))} and one Name.hence")
        try:
            text = data[f"{folder.name}/scenarios.json"].decode()
            plan = json.loads(text, object_pairs_hook=unique, parse_float=whole_number, parse_constant=whole_number)
            check_plan(plan)
        except (Failure, AssertionError, ValueError) as exc:
            raise Failure(f"{folder.name}/scenarios.json: {exc}") from exc
        projects[folder.name] = dict(source=sources[0], text=data[f"{folder.name}/{sources[0]}"], plan=plan)
    return sha(raw), projects


def whole_number(text):
    raise ValueError(f"write {text} as a whole decimal number")


def keys(data, required, optional, where):
    need(isinstance(data, dict), f"{where}: expected an object")
    need(set(required) <= data.keys(), f"{where}: missing {sorted(set(required) - data.keys())}")
    need(data.keys() <= set(required) | set(optional),
         f"{where}: unknown {sorted(data.keys() - set(required) - set(optional))}")


def count(value, where):
    need(type(value) is int and 0 <= value < WORD, f"{where}: expected a whole number below 2^256")
    return value


def rows(data, where):
    """Views and replies are rows of a signature, its arguments and its results."""
    need(isinstance(data, list), f"{where}: expected a list of [signature, arguments, results]")
    for row in data:
        need(isinstance(row, list) and len(row) == 3 and isinstance(row[1], list) and isinstance(row[2], list),
             f"{where}: expected [signature, arguments, results], got {row}")
        arguments(row[0])


def failure(data, where):
    need(isinstance(data, list) and (not data or re.fullmatch(NAME, str(data[0]))),
         f"{where}: an error is [] or a name with its arguments")


def check_plan(plan):
    """Check everything that needs neither the contract nor its ABI."""
    keys(plan, {"accounts", "deploy", "histories"}, {"tokens", "contracts", "rejectedDeployments"}, "scenarios")
    accounts, tokens, contracts = plan["accounts"], plan.setdefault("tokens", {}), plan.setdefault("contracts", {})
    need(isinstance(accounts, list) and accounts and isinstance(tokens, dict) and isinstance(contracts, dict),
         "accounts is a list of names, tokens and contracts are objects")
    names = [*accounts, *tokens, *contracts]
    need(all(isinstance(n, str) and re.fullmatch(NAME, n) and n not in RESERVED for n in names)
         and len(set(names)) == len(names), "names must be distinct identifiers other than this and zero")

    def amounts(data, holders, where):
        need(isinstance(data, dict), f"{where}: expected amounts by name")
        for name, value in data.items():
            need(name in holders, f"{where}: unknown holder {name}")
            count(value, where)

    def replies(data, where):
        need(isinstance(data, dict), f"{where}: expected replies by contract")
        for name, table in data.items():
            need(name in contracts, f"{where}: unknown contract {name}")
            rows(table, f"{where} {name}")

    def sender(row, where):
        need(row["sender"] in accounts, f"{where}: the sender is not one of the accounts")
        need(isinstance(row["args"], list), f"{where}: args is a list")
        count(row.get("value", 0), where)

    for token, holders in tokens.items():
        amounts(holders, accounts, token)
        need(sum(holders.values()) < WORD, f"{token}: the total exceeds 2^256")
    replies(contracts, "contracts")
    keys(plan["deploy"], {"sender", "args"}, {"value"}, "deploy")
    sender(plan["deploy"], "deploy")
    for i, row in enumerate(plan.setdefault("rejectedDeployments", []), 1):
        keys(row, {"sender", "args", "error"}, {"value"}, f"rejected deployment {i}")
        sender(row, f"rejected deployment {i}")
        failure(row["error"], f"rejected deployment {i}")
    need(isinstance(plan["histories"], dict) and plan["histories"], "expected at least one history")
    for title, steps in plan["histories"].items():
        need(isinstance(steps, list) and steps, f"{title}: expected a list of calls")
        for i, step in enumerate(steps, 1):
            where = f"{title}, call {i}"
            keys(step, {"sender", "call", "args"}, STEP, where)
            sender(step, where)
            arguments(step["call"])
            count(step.get("time", 0), where)
            replies(step.get("set", {}), where)
            rows(step.get("views", []), where)
            if "error" in step:
                need(not {"return", "events"} & step.keys(), f"{where}: a failed call has no result and no events")
                failure(step["error"], where)
            else:
                need({"return", "events"} <= step.keys(), f"{where}: state return and events, or error")
                need(isinstance(step["return"], list) and isinstance(step["events"], list)
                     and all(isinstance(e, list) and e and re.fullmatch(NAME, str(e[0])) for e in step["events"]),
                     f"{where}: return is a list, and an event is a name with its arguments")
            need(isinstance(step.get("tokens", {}), dict), f"{where}: expected balances by token")
            for token, holders in step.get("tokens", {}).items():
                need(token in tokens, f"{where}: unknown token {token}")
                amounts(holders, {*accounts, *contracts, "this"}, where)


# ---- ABI

def split(text):
    """Split at the commas outside parentheses."""
    parts, depth, last = [], 0, 0
    for i, c in enumerate(text):
        depth += (c == "(") - (c == ")")
        if c == "," and depth == 0:
            parts.append(text[last:i])
            last = i + 1
    return [*parts, text[last:]] if text else []


def arguments(signature):
    """Types of the arguments in a canonical signature."""
    match = re.fullmatch(rf"{NAME}\((.*)\)", signature) if isinstance(signature, str) else None
    need(match, f"expected a signature such as deposit(uint256), got {signature}")
    types = split(match[1])
    for kind in types:
        dynamic(kind)
    return types


def canonical(item):
    """Type of one abi.json parameter."""
    kind = item["type"]
    if kind.startswith("tuple"):
        return "(" + ",".join(map(canonical, item["components"])) + ")" + kind.removeprefix("tuple")
    return kind


def shape(kind):
    """Element types of an array or tuple. The length of T[] is None."""
    if match := re.fullmatch(r"(.+)\[(\d*)\]", kind):
        return match[1], int(match[2]) if match[2] else None
    if kind.startswith("("):
        need(kind.endswith(")"), f"unknown type {kind}")
        return split(kind[1:-1]), None
    return None


def dynamic(kind):
    if kind in ("string", "bytes"):
        return True
    if parts := shape(kind):
        inner, size = parts
        return any(map(dynamic, inner)) if isinstance(inner, list) else size is None or dynamic(inner)
    match = re.fullmatch(r"address|bool|(uint|int)([1-9]\d*)|bytes([1-9]\d*)", kind)
    need(match and int(match[2] or 8) % 8 == 0 and int(match[2] or 8) <= 256 and int(match[3] or 1) <= 32,
         f"unknown type {kind}")
    return False


def encode_all(kinds, values, names):
    need(isinstance(values, list) and len(kinds) == len(values), f"expected {len(kinds)} values for {kinds}, got {values}")
    parts = [(dynamic(k), encode(k, v, names)) for k, v in zip(kinds, values)]
    size = sum(32 if far else len(data) for far, data in parts)
    head, tail = b"", b""
    for far, data in parts:
        head += (size + len(tail)).to_bytes(32, "big") if far else data
        tail += data if far else b""
    return head + tail


def encode(kind, value, names):
    """Encode a value from scenarios.json. NAMES maps names to addresses."""
    if parts := shape(kind):
        inner, size = parts
        if isinstance(inner, list):
            return encode_all(inner, value, names)
        need(isinstance(value, list) and size in (None, len(value)), f"expected a list for {kind}, got {value}")
        prefix = len(value).to_bytes(32, "big") if size is None else b""
        return prefix + encode_all([inner] * len(value), value, names)
    if kind == "address":
        if isinstance(value, str) and re.fullmatch("0x[0-9a-fA-F]{40}", value):
            return bytes(12) + bytes.fromhex(value[2:])
        need(isinstance(value, str) and value in names, f"unknown address {value}")
        return bytes(12) + bytes.fromhex(names[value][2:])
    if kind == "bool":
        need(type(value) is bool, f"expected true or false, got {value}")
        return int(value).to_bytes(32, "big")
    if kind == "string":
        need(isinstance(value, str), f"expected a text, got {value}")
        data = value.encode()
    elif kind.startswith("bytes"):
        need(isinstance(value, str) and re.fullmatch("0x([0-9a-fA-F]{2})*", value), f"expected 0x and hex digits, got {value}")
        data = bytes.fromhex(value[2:])
    else:
        need(type(value) is int, f"expected a whole number for {kind}, got {value}")
        bits = int(kind.lstrip("uint"))
        low, high = (0, 1 << bits) if kind.startswith("u") else (-(1 << bits - 1), 1 << bits - 1)
        need(low <= value < high, f"{value} does not fit {kind}")
        return (value % WORD).to_bytes(32, "big")
    padded = data + bytes(-len(data) % 32)
    if kind in ("string", "bytes"):
        return len(data).to_bytes(32, "big") + padded
    need(len(data) == int(kind.removeprefix("bytes")), f"{value} is not {kind}")
    return padded


class Interface:
    """The ABI in the package. KECCAK maps bytes to a digest."""

    def __init__(self, abi, keccak):
        self.keccak, self.methods, self.events, self.errors, self.constructor = keccak, {}, {}, {}, []
        for item in abi:
            inputs = [canonical(x) for x in item.get("inputs", ())]
            if item["type"] == "constructor":
                self.constructor = inputs
            elif item["type"] == "function":
                self.methods[f"{item['name']}({','.join(inputs)})"] = [canonical(x) for x in item["outputs"]]
            elif item["type"] in ("event", "error"):
                table = self.events if item["type"] == "event" else self.errors
                need((item["name"], len(inputs)) not in table, f"two declarations of {item['name']}")
                table[item["name"], len(inputs)] = inputs, [x.get("indexed", False) for x in item["inputs"]]
        self.errors.setdefault(("Error", 1), (["string"], [False]))

    def request(self, signature, args, names):
        return self.keccak(signature.encode())[:4] + encode_all(arguments(signature), args, names)

    def result(self, signature, values, names):
        need(signature in self.methods, f"the contract has no method {signature}")
        return encode_all(self.methods[signature], values, names)

    def payload(self, table, row, names):
        kinds, indexed = table.get((row[0], len(row) - 1), (None, None))
        need(kinds is not None, f"the contract does not declare {row[0]} with {len(row) - 1} values")
        return f"{row[0]}({','.join(kinds)})".encode(), kinds, indexed

    def error(self, row, names):
        if not row:
            return b""
        signature, kinds, _ = self.payload(self.errors, row, names)
        return self.keccak(signature)[:4] + encode_all(kinds, row[1:], names)

    def event(self, row, names):
        signature, kinds, indexed = self.payload(self.events, row, names)
        topics, data = [self.keccak(signature)], []
        for kind, value, topic in zip(kinds, row[1:], indexed):
            if not topic:
                data.append((kind, value))
            elif shape(kind) or dynamic(kind):
                need(kind == "string" or kind == "bytes", f"an indexed {kind} is not supported")
                raw = value.encode() if kind == "string" else bytes.fromhex(value[2:])
                topics.append(self.keccak(raw))
            else:
                topics.append(encode(kind, value, names))
        return dict(topics=["0x" + t.hex() for t in topics],
                    data="0x" + encode_all([k for k, _ in data], [v for _, v in data], names).hex())


# ---- Replay

def scripted(table):
    """Runtime code that answers fixed requests by the hash of their calldata and rejects all others."""
    word = lambda n: n.to_bytes(2, "big")
    # CALLDATASIZE PUSH0 PUSH0 CALLDATACOPY CALLDATASIZE PUSH0 KECCAK256
    head = bytes.fromhex("365f5f37365f20")
    # DUP1 PUSH32 digest EQ PUSH2 block JUMPI
    test = lambda digest, block: b"\x80\x7f" + digest + b"\x14\x61" + word(block) + b"\x57"
    # JUMPDEST PUSH2 length DUP1 PUSH2 offset PUSH0 CODECOPY PUSH0 RETURN
    answer = lambda length, offset: b"\x5b\x61" + word(length) + b"\x80\x61" + word(offset) + b"\x5f\x39\x5f\xf3"
    size = len(answer(0, 0))
    first = len(head) + len(test(bytes(32), 0)) * len(table) + len(core_suite.REVERT)
    data, base, tests, blocks = b"", first + size * len(table), b"", b""
    for i, (digest, reply) in enumerate(table):
        tests += test(digest, first + size * i)
        blocks += answer(len(reply), base + len(data))
        data += reply
    return head + tests + core_suite.REVERT + blocks + data


def address(name):
    return "0x" + sha256(b"hence round " + name.encode()).hexdigest()[-40:]


def intrinsic(data, creation=False):
    """Cancun gas of a transaction before its first instruction."""
    zeros = data.count(0)
    words = (len(data) + 31) // 32
    return 21_000 + 4 * zeros + 16 * (len(data) - zeros) + (32_000 + 2 * words if creation else 0)


class Replay:
    """One node. Every history starts from a new deployment on it."""

    def __init__(self, rpc, plan, package, gas):
        self.rpc, self.plan, self.gas = rpc, plan, gas
        self.keccak = lambda data: bytes.fromhex(rpc.keccak(data)[2:])
        self.abi = Interface(json.loads((package / "abi.json").read_text()), self.keccak)
        self.creation = core_suite.read_hex(package / "creation.hex")
        self.runtime = core_suite.read_hex(package / "runtime.hex")
        places = json.loads((package / "hints.json").read_text()).get("places", {})
        self.holes = [(at, n) for p in places.values() for at, n, *_ in p.get("code", ())]
        self.names = {n: address(n) for n in (*plan["accounts"], *plan["tokens"], *plan["contracts"])}
        self.names["zero"] = "0x" + "0" * 40
        self.time, self.seen, self.checks = START, set(), 0

    def send(self, sender, data, to=None, value=0, bound=None, creation=False):
        """Read the reply first, then send the same transaction at the same time."""
        # With a certified bound the frame gets exactly that much gas.
        gas = LIMIT if bound is None else min(LIMIT, intrinsic(data, creation) + bound)
        tx = {"from": self.names[sender], "data": "0x" + data.hex(), "gas": hex(gas), "value": hex(value)}
        tx |= {"to": to} if to else {}
        ok, reply = self.query(tx)
        self.rpc.call("evm_setNextBlockTimestamp", self.time)
        receipt = self.rpc.send(tx)
        need(int(receipt["status"], 16) == ok, "the transaction and the read-only call differ")
        return ok, reply, receipt

    def query(self, tx):
        reply = self.rpc.request(dict(id=1, jsonrpc="2.0", method="eth_call",
                                      params=[tx, "latest", {}, {"time": hex(self.time)}]))
        if "result" in reply:
            return True, bytes.fromhex(reply["result"][2:])
        need(reply["error"]["code"] == 3 or "OutOfGas" in reply["error"]["message"], f"unexpected reply {reply}")
        return False, bytes.fromhex(reply["error"].get("data", "0x")[2:])

    def answers(self, replies):
        for name, table in replies.items():
            code = scripted([(self.keccak(self.keccak(sig.encode())[:4] + encode_all(arguments(sig), args, self.names)),
                              b"".join(self.plain(v) for v in result)) for sig, args, result in table])
            self.rpc.call("anvil_setCode", self.names[name], "0x" + code.hex())

    def plain(self, value):
        """A scripted contract has no ABI. Its results are numbers, names and booleans."""
        kind = "bool" if type(value) is bool else "address" if isinstance(value, str) else "uint256"
        return encode("int256" if type(value) is int and value < 0 else kind, value, self.names)

    def deploy(self, row, error=None):
        data = self.creation + encode_all(self.abi.constructor, row["args"], self.names)
        bound = self.gas["constructor"]
        ok, reply, receipt = self.send(row["sender"], data, None, row.get("value", 0), bound, True)
        if error is not None:
            need(not ok, "this deployment must fail")
            need(reply == self.abi.error(error, self.names), f"expected {error}, got 0x{reply.hex()}")
            self.seen |= {("error", *error[:1])}
            return
        need(ok, f"the deployment failed with 0x{reply.hex()}")
        self.names["this"] = receipt["contractAddress"]
        code = bytearray.fromhex(self.rpc.call("eth_getCode", self.names["this"], "latest")[2:])
        for at, n in self.holes:    # the constructor fills them, and the histories show with what
            code[at:at + n] = bytes(n)
        need(code == self.runtime, "the deployed code differs from the package")

    def prepare(self):
        runtime = (ROOT / "experiment/erc20/reference.runtime.hex").read_text().strip()
        for name in self.plan["accounts"]:
            self.rpc.call("anvil_impersonateAccount", self.names[name])
            self.rpc.call("anvil_setBalance", self.names[name], hex(10**27))
        for name, holders in self.plan["tokens"].items():
            # OpenZeppelin keeps the balances at slot 0 and the total at slot 2.
            self.rpc.call("anvil_setCode", self.names[name], "0x" + runtime.removeprefix("0x"))
            slots = {self.keccak(encode_all(["address", "uint256"], [n, 0], self.names)): v for n, v in holders.items()}
            slots[bytes(31) + b"\x02"] = sum(holders.values())
            for slot, value in slots.items():
                self.rpc.call("anvil_setStorageAt", self.names[name], "0x" + slot.hex(), "0x" + value.to_bytes(32, "big").hex())
        self.answers(self.plan["contracts"])

    def view(self, to, signature, args, expected):
        data = self.keccak(signature.encode())[:4] + encode_all(arguments(signature), args, self.names)
        ok, reply = self.query({"to": to, "data": "0x" + data.hex(), "gas": hex(LIMIT)})
        self.checks += 1
        need(ok and reply == expected, f"{signature} of {args} gives {'' if ok else 'an error '}0x{reply.hex()}, "
             f"expected 0x{expected.hex()}")

    def step(self, row):
        self.time += row.get("time", 0)
        self.answers(row.get("set", {}))
        signature, this = row["call"], self.names["this"]
        need(signature in self.abi.methods, f"the contract has no method {signature}")
        ok, reply, receipt = self.send(row["sender"], self.abi.request(signature, row["args"], self.names), this,
                                       row.get("value", 0), self.gas[signature])
        self.seen.add(("method", signature))
        if "error" in row:
            need(not ok, f"the call succeeded with 0x{reply.hex()}, expected an error")
            expected = self.abi.error(row["error"], self.names)
            self.seen |= {("error", *row["error"][:1])}
        else:
            need(ok, f"the call failed with 0x{reply.hex()}")
            expected = self.abi.result(signature, row["return"], self.names)
            logs = [dict(topics=x["topics"], data=x["data"]) for x in receipt["logs"] if x["address"] == this.lower()]
            wanted = [self.abi.event(e, self.names) for e in row["events"]]
            need(logs == wanted, f"the events are {logs}, expected {wanted}")
            self.seen |= {("event", e[0]) for e in row["events"]}
        need(reply == expected, f"the reply is 0x{reply.hex()}, expected 0x{expected.hex()}")
        for view, args, result in row.get("views", []):
            self.view(this, view, args, self.abi.result(view, result, self.names))
            self.seen.add(("method", view))
        for token, holders in row.get("tokens", {}).items():
            for holder, amount in holders.items():
                self.view(self.names[token], "balanceOf(address)", [holder], amount.to_bytes(32, "big"))

    def history(self, steps):
        self.prepare()
        self.deploy(self.plan["deploy"])
        for name in self.plan["accounts"]:
            for token in self.plan["tokens"]:
                data = self.keccak(b"approve(address,uint256)")[:4] + encode_all(
                    ["address", "uint256"], ["this", WORD - 1], self.names)
                need(self.send(name, data, self.names[token])[0], "a test token rejected an approval")
        for i, row in enumerate(steps, 1):
            try:
                self.step(row)
            except Failure as exc:
                raise Failure(f"call {i}, {row['call']} by {row['sender']}: {exc}") from exc


def replay(plan, package, report):
    """Run all histories. Every one gets its own node, because time only moves forward."""
    entries = [dict(report["constructor"], signature="constructor"), *report["methods"]]
    # Gas used by callees is not part of the certified bound.
    gas = {e["signature"]: None if e["calls"] else e["gas"] for e in entries}
    seen, results = set(), []

    def fresh(title, action):
        with chain.anvil() as rpc:
            node = Replay(rpc, plan, package, gas)
            try:
                action(node)
                results.append(dict(history=title, status="passed", checks=node.checks))
            except Failure as exc:
                results.append(dict(history=title, status="failed", error=str(exc)))
            seen.update(node.seen)
            return node.abi

    for title, steps in plan["histories"].items():
        abi = fresh(title, lambda node: node.history(steps))
    for i, row in enumerate(plan["rejectedDeployments"], 1):
        fresh(f"rejected deployment {i}", lambda node: (node.prepare(), node.deploy(row, row["error"])))
    declared = ({("method", m) for m in abi.methods} | {("event", n) for n, _ in abi.events}
                | {("error", n) for n, _ in abi.errors if n != "Error"})
    return results, sorted(" ".join(x) for x in declared - seen)


# ---- Round

def drive(driver, out, action, *args, env=None):
    """Keep the complete output of one driver command."""
    with (out / f"{action}.log").open("xb") as log:
        code = subprocess.run([*driver, action, *map(str, args), "--block-gas-limit", str(LIMIT), "--json"],
                              cwd=out, env=env, stdout=subprocess.PIPE, stderr=log, timeout=core_suite.TIMEOUT)
        log.write(code.stdout)
    return core_suite.outcome(action, code.returncode, code.stdout.decode())


def check_project(out, driver, project, env=None):
    """Build, verify and replay one project. Differences are results, not errors of this program."""
    out.mkdir()
    source = out / project["source"]
    source.write_bytes(project["text"])
    built, package = out / "built", out / "package"
    for action, folder in (("build", built), ("verify", package)):
        report = drive(driver, out, action, source, folder, env=env)
        if report["status"] == "rejected":
            return dict(result="rejected", stage=action, report=report)
        if action == "build":
            first = report
            built.rename(package)
    need(core_suite.same(first, report), "build and verify reports differ")
    core_suite.check_package(report, package, source, LIMIT, report["premises"])
    results, uncovered = replay(project["plan"], package, report)
    failed = any(r["status"] == "failed" for r in results)
    # A reviewer reads the conditions, the premises and the parts that no history reached.
    return dict(result="different" if failed else "passed", histories=results, uncovered=uncovered,
                premises=report["premises"], report=report)


@contextmanager
def frozen(work, out, archive, anvil):
    """Only the approved archive and the pinned Anvil run."""
    tarball, binary, prefix = work / "candidate.tgz", work / "anvil-bin", work / "global"
    tarball.write_bytes(archive)
    binary.mkdir()
    node = binary / "anvil"
    node.write_bytes(read(anvil, 1 << 27))
    toolchain.verify(node, toolchain.TOOLS["anvil"][1])
    node.chmod(0o700)
    before = os.environ.copy()
    try:
        os.environ.update(XDG_CACHE_HOME=str(work / "cache"))
        with (out / "install.log").open("x") as log:
            subprocess.run(["npm", "install", "--prefix", prefix, "--cache", work / "npm-cache", "--global", "--offline",
                            "--ignore-scripts", tarball], check=True, stdout=log, stderr=subprocess.STDOUT)
        os.environ["PATH"] = str(binary) + os.pathsep + before["PATH"]
        # npm/hence.cjs chooses the Python, the solvers and the version of Lean.
        yield (str(prefix / "bin/hence"),), os.environ.copy()
    finally:
        os.environ.clear()
        os.environ.update(before)


def execute(out, digest, projects, start, **facts):
    """START yields the driver and its environment."""
    out.mkdir(mode=0o700)
    results = {}
    with start() as (driver, env):
        for name, project in projects.items():
            print(f"Checking {name}", flush=True)
            try:
                results[name] = check_project(out / name, driver, project, env)
            except (Failure, OSError, KeyError, TypeError, ValueError, RuntimeError, subprocess.SubprocessError) as exc:
                # An engine error or a fault in this runner. The operator decides which.
                results[name] = dict(result="error", error=f"{type(exc).__name__}: {exc}")
            print(f"{name}  {results[name]['result']}  {results[name].get('error', '')}".rstrip(), flush=True)
    files = {str(f.relative_to(out)): sha(f.read_bytes()) for f in sorted(out.rglob("*")) if f.is_file()}
    report = dict(schema="hence.round.v1", submissionSha256=digest, **facts, projects=results, files=files,
                  authorAndTimingVerified=False)
    (out / "report.json").write_bytes(dump(report))
    print(out / "report.json", flush=True)
    return all(r["result"] == "passed" for r in results.values())


def wrong(plan):
    """The plan with one expected number too high, in the first call that returns one."""
    changed = copy.deepcopy(plan)
    for step in (x for steps in changed["histories"].values() for x in steps):
        for i, value in enumerate(step.get("return", ())):
            if type(value) is int:
                step["return"][i] += 1
                return changed
    raise Failure("no call of the plan returns a number")


def current(archive):
    """The engine in ARCHIVE has to be the one of this checkout. An older archive would pass, and say nothing about this state."""
    with tarfile.open(fileobj=io.BytesIO(archive)) as outer, tarfile.open(fileobj=outer.extractfile("package/npm/engine.tar.gz")) as engine:
        # The bundled Python and its packages are not files of the checkout.
        files = {f.name.removeprefix("./"): engine.extractfile(f).read() for f in engine if f.isfile() and not f.name.startswith("./python/")}
    need(any(name.startswith("Hence/Core/") for name in files), "the archive has no engine")
    other = sorted(name for name, data in files.items() if not (ROOT / name).is_file() or (ROOT / name).read_bytes() != data)
    need(not other, f"the archive belongs to another state of this checkout, run `npm run bundle`: {len(other)} files differ, {', '.join(other[:3])}")


def rehearse(archive, anvil, out):
    """The whole procedure without an independent author. It says something about ARCHIVE, or the one in dist, and this runner."""
    digest, projects = submission(ROOT / "tests/core/round")
    data = read(archive or ROOT / "dist" / beta_ci.archive_name(), 1 << 28)
    if not archive:
        current(data)
    with TemporaryDirectory(prefix="hence-round-") as tmp:
        passed = execute(out, digest, projects, partial(frozen, Path(tmp), out, data, anvil), rehearsal=True)
    need(passed, "the rehearsal pair did not pass")
    for name, project in projects.items():
        results, _ = replay(wrong(project["plan"]), out / name / "package", json.loads((out / "report.json").read_text())["projects"][name]["report"])
        need([r["status"] for r in results].count("failed") == 1, f"nobody noticed the wrong expected result of {name}")
        print(f"{name}  the wrong expected result was noticed", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    modes = parser.add_subparsers(dest="mode", required=True)
    for name in ("check", "run"):
        cmd = modes.add_parser(name)
        cmd.add_argument("submission", type=Path)
        cmd.add_argument("--sums-sha256", required=name == "run", help="recorded digest of SHA256SUMS")
        if name == "run":
            cmd.add_argument("--candidate-commit", required=True)
            cmd.add_argument("--archive", type=Path, required=True)
            cmd.add_argument("--archive-sha256", required=True)
            cmd.add_argument("--anvil", type=Path, default=toolchain.BIN / "anvil")
            cmd.add_argument("--out", type=Path, required=True, help="new directory for packages, logs and the report")
    cmd = modes.add_parser("rehearse")
    cmd.add_argument("--archive", type=Path, help="a frozen archive, which can be of another commit. Without it the one in dist has to fit this checkout")
    cmd.add_argument("--anvil", type=Path, default=toolchain.BIN / "anvil")
    args = parser.parse_args()
    if not __debug__:
        parser.error("enable assertions")
    try:
        if args.mode == "rehearse":
            with TemporaryDirectory(prefix="hence-rehearsal-") as tmp:
                rehearse(args.archive, args.anvil, Path(tmp) / "out")
            return
        digest, projects = submission(args.submission, args.sums_sha256)
        if args.mode == "check":
            for name, project in projects.items():
                calls = sum(map(len, project["plan"]["histories"].values()))
                print(f"{name}  {project['source']}, {len(project['plan']['histories'])} histories, {calls} calls")
            print(f"SHA256SUMS {digest}")
            return
        need(re.fullmatch("[0-9a-f]{40}", args.candidate_commit), "expected the full candidate commit")
        archive = read(args.archive, 1 << 28)
        need(sha(archive) == args.archive_sha256, "the archive differs from the public record")
        out = args.out.absolute()
        need(not out.is_relative_to(args.submission.resolve()), "use an output directory outside the submission")
        with TemporaryDirectory(prefix="hence-round-") as tmp:
            passed = execute(out, digest, projects, partial(frozen, Path(tmp), out, archive, args.anvil),
                             candidateCommit=args.candidate_commit, archiveSha256=args.archive_sha256, runner=beta_ci.checkout())
    except (Failure, AssertionError, OSError, ValueError, subprocess.SubprocessError) as exc:
        parser.exit(1, f"Round check failed ({type(exc).__name__}) {exc}\n")
    raise SystemExit(0 if passed else 3)


if __name__ == "__main__":
    main()
