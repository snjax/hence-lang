"""Untrusted, specialized code generator for FixedToken. No runtime dependencies."""
import argparse
from dataclasses import dataclass, field, replace
from itertools import accumulate
import hashlib
import json
from pathlib import Path


HERE = Path(__file__).resolve().parent
SELECTORS = json.loads((HERE.parent / "experiment/dispatch/erc20.selectors.json").read_text())
SUPPLY = 10**24
TRANSFER = "0xddf252ad1be2c89b69c2b068fc378daa952ba7f163c4a11628f55a4df523b3ef"
APPROVAL = "0x8c5be1e5ebec7d5bd14f71427d1e84f3dd0314c0f7b2291e5b200ac8c7c3b925"
OPS = {
    "MULMOD": 0x09, "LOG4": 0xa4,
    "STOP": 0x00, "MUL": 0x02, "DIV": 0x04, "MOD": 0x06, "GT": 0x11, "AND": 0x16, "ADDRESS": 0x30,
    "RETURNDATASIZE": 0x3d, "MLOAD": 0x51, "GAS": 0x5a, "TLOAD": 0x5c, "TSTORE": 0x5d,
    "LOG2": 0xa2, "CALL": 0xf1, "STATICCALL": 0xfa, "SELFBALANCE": 0x47, "TIMESTAMP": 0x42,
    "ADD": 0x01, "SUB": 0x03, "LT": 0x10, "EQ": 0x14, "ISZERO": 0x15,
    "OR": 0x17, "XOR": 0x18, "NOT": 0x19, "BYTE": 0x1a, "SHL": 0x1b, "SHR": 0x1c,
    "KECCAK": 0x20, "CALLER": 0x33, "VALUE": 0x34, "LOAD": 0x35, "SIZE": 0x36,
    "CODECOPY": 0x39, "POP": 0x50, "STORE": 0x52, "SLOAD": 0x54, "SSTORE": 0x55,
    "JUMP": 0x56, "JUMPI": 0x57, "MSIZE": 0x59, "DEST": 0x5b,
    **{f"DUP{i}": 0x7f+i for i in range(1, 17)},
    **{f"SWAP{i}": 0x8f+i for i in range(1, 17)},
    "LOG3": 0xa3, "RETURN": 0xf3, "REVERT": 0xfd,
}


def push(n):
    size = (n.bit_length() + 7) // 8
    if size > 32:
        raise ValueError(f"PUSH too wide: {n}")
    return bytes([0x5f + size]) + n.to_bytes(size, "big")


@dataclass
class Image:
    """Re-assemble to a fixed point after selecting the shortest PUSH for each label."""
    source: list = field(default_factory=list)
    labels: dict = field(default_factory=dict)

    def emit(self, text):
        self.source.extend(text.split())

    def prepared(self):
        """Assemble invariant runs once before trying alternative prefix lengths.

        Keep references, alignment and tables symbolic. Every trial still
        starts with fresh labels and converges independently in link().
        """
        source = []
        run = bytearray()
        for op in self.source:
            if type(op) is bytes:
                run.extend(op)
            elif op in OPS:
                run.append(OPS[op])
            elif op.endswith(":") or op.startswith("@") or op in ("ALIGN2", "TABLE"):
                if run:
                    source.append(bytes(run))
                    run.clear()
                source.append(op)
            else:
                run.extend(push(int(op, 0)))
        if run:
            source.append(bytes(run))
        return Image(source)

    def fixed(self, size, miss):
        space = [b"\x5f" * miss, "reject:", b"\x5f" * (size - miss)]
        image = replace(self, source=space + self.source, labels={})
        return image.link(), image.labels

    def relocatable(self):
        """Index a prepared body with only raw bytes and label references."""
        if any(type(op) is not bytes and not op.endswith(":") and not op.startswith("@")
               for op in self.source):
            return self  # keep table and alignment semantics in the general linker
        return Relocations(self.source)

    def could_match(self, code, pc):
        """Reject a mismatched body before solving label widths.

        An @reference emits one PUSH. Its width in the candidate is useful
        only to skip the operand here. Never use it for relocation: even on
        a hit, link() must still compute every PC and check the full bytes.
        """
        for op in self.source:
            if type(op) is bytes:
                raw = op
            elif op in OPS:
                if pc >= len(code) or code[pc] != OPS[op]:
                    return False
                pc += 1
                continue
            elif op.endswith(":"):
                continue
            elif op.startswith("@"):
                if pc >= len(code) or not 0x5f <= code[pc] <= 0x7f:
                    return False
                pc += 1 + code[pc] - 0x5f
                continue
            elif op in ("ALIGN2", "TABLE"):
                return True  # defer table and padding to the linker
            else:
                raw = push(int(op, 0))
            if not code.startswith(raw, pc):
                return False
            pc += len(raw)
        return pc == len(code)

    def link(self, table=None):
        for _ in range(len(self.source)):
            labels = {}
            code = bytearray()
            for op in self.source:
                if type(op) is bytes:
                    code.extend(op)
                elif op.endswith(":"):
                    name = op[:-1]
                    if name in labels:
                        raise ValueError("duplicate label " + name)
                    labels[name] = len(code)
                elif op == "ALIGN2":
                    if len(code) % 2:
                        code.append(0)  # unreachable after terminal instruction
                elif op == "TABLE":
                    code.append(0x7f)
                    code.extend(self.labels.get(k, 0) // 2 for k in table)
                elif op in OPS:
                    code.append(OPS[op])
                elif op.startswith("@"):
                    code.extend(push(self.labels.get(op[1:], 1)))
                else:
                    code.extend(push(int(op, 0)))
            if self.labels == labels:
                for op in self.source:
                    if type(op) is not bytes and op.startswith("@") and op[1:] not in labels:
                        raise ValueError("undefined label " + op)
                if table and any(labels[k] % 2 for k in table):
                    raise ValueError("misaligned dispatch target")
                return bytes(code)
            self.labels = labels
        raise ValueError("layout did not converge")


class Relocations:
    """A label PC is prefix length + literal bytes + preceding PUSH widths."""

    def __init__(self, source):
        self.labels = {}
        self.refs = []
        # The original linker prepends three prefix operations and needs
        # one last pass to observe equal label maps.
        self.limit = len(source) + 2
        self.parts = [b""]
        offset = 0
        for op in source:
            if type(op) is bytes:
                self.parts[-1] += op
                offset += len(op)
            elif op.startswith("@") and not op.endswith(":"):
                self.refs.append(op[1:])
                self.parts.append(b"")
            else:
                name = op[:-1]
                if name == "reject" or name in self.labels:
                    raise ValueError("duplicate label " + name)
                self.labels[name] = offset, len(self.refs)
        self.targets = tuple(dict.fromkeys(self.refs))
        for name in self.targets:
            if name != "reject" and name not in self.labels:
                raise ValueError("undefined label @" + name)

    def fixed(self, size, miss):
        # Same starting PUSH1 guesses as Image.link, even on the second
        # trial. Resolve just the referenced PCs until widths stabilize.
        if not 0 <= miss <= size:
            raise ValueError("rejection PC outside prefix")
        widths = [2] * len(self.refs)
        for _ in range(self.limit):
            ends = list(accumulate(widths, initial=size))
            values = {}
            for name in self.targets:
                if name == "reject":
                    values[name] = push(miss)
                else:
                    offset, i = self.labels[name]
                    values[name] = push(ends[i] + offset)
            updated = [len(values[name]) for name in self.refs]
            if updated == widths:
                labels = {name: ends[i] + pos for name, (pos, i) in self.labels.items()}
                labels["reject"] = miss
                data = [b"\x5f" * size, self.parts[0]]
                for name, part in zip(self.refs, self.parts[1:]):
                    data.extend((values[name], part))
                return b"".join(data), labels
            widths = updated
        raise ValueError("layout did not converge")


def jumpdests(raw):
    dests = []
    pc = 0
    while pc < len(raw):
        op = raw[pc]
        if op == 0x5b:
            dests.append(pc)
        pc += 1 + (op - 0x5f if 0x60 <= op <= 0x7f else 0)

    return dests[::-1]


def lean_module(name, raw, init, reject):
    def rows(bs):
        return ",\n  ".join(",".join(map(str, bs[k:k+24])) for k in range(0, len(bs), 24))

    return f"""-- Generated by backend/{name.lower()}.py.
import FormalEVM.EVM.Machine

namespace FormalEVM.{name}

def code : EVM.Bytes := [
  {rows(raw)}]

def init : EVM.Bytes := [
  {rows(init[:-len(raw)])}] ++ code

def reject : Nat := {reject}

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 12000 in
theorem destinations : EVM.jumpdests code = {jumpdests(raw)} := by decide +kernel

end FormalEVM.{name}
"""


def dispatch():
    entries = {}
    table = ["reject"] * 32
    for signature, raw in SELECTORS.items():
        name, args = signature[:-1].split("(")
        n = len(args.split(",")) if args else 0
        selector = int(raw, 16)
        slot = selector >> 27
        if table[slot] != "reject" or selector % 256 == 0:
            raise ValueError("FixedToken selector precondition failed: " + signature)
        table[slot] = name
        entries[name] = dict(signature=signature, selector=selector, slot=slot, size=4 + 32*n)
    return table, entries


def runtime():
    table, entries = dispatch()
    code = Image()
    emit = code.emit

    def method(name):
        entry = entries[name]
        emit(f"ALIGN2 {name}: DEST {entry['selector']} XOR VALUE OR")
        # The last selector byte is nonzero, while LOAD right-pads short inputs with zero.
        if entry["size"] > 4:
            emit(f"{entry['size']} SIZE LT OR")
        emit(f"@reject JUMPI {name}.body:")

    emit("0 LOAD 224 SHR TABLE DUP2 27 SHR BYTE 1 SHL JUMP")
    emit("ALIGN2 reject: DEST 0 0 REVERT")

    emit("invalidApprover: DEST 0xe602df05 @invalidAddress JUMP")
    emit("invalidSpender: DEST 0x94280d62 @invalidAddress JUMP")
    emit("invalidSender: DEST 0x96c6fd1e @invalidAddress JUMP")
    emit("invalidReceiver: DEST 0xec442f05")
    emit("invalidAddress: DEST 0 STORE 0 32 STORE 36 28 REVERT")
    emit("lowAllowance: DEST CALLER 32 STORE 0xfb8f41b2 @insufficient JUMP")
    emit("lowBalance: DEST DUP4 32 STORE 0xe450d38c")
    emit("insufficient: DEST 0 STORE 64 STORE POP 96 STORE 100 28 REVERT")

    method("allowance")
    emit("4 LOAD DUP1 0 STORE 36 LOAD OR 160 SHR @reject JUMPI")
    emit("1 32 STORE 64 0 KECCAK 32 STORE 36 LOAD 0 STORE @get JUMP")

    method("balanceOf")
    emit("4 LOAD DUP1 0 STORE 160 SHR @reject JUMPI")
    emit("get: DEST 64 0 KECCAK SLOAD 0 STORE 32 0 RETURN")

    method("decimals")
    emit("18 0 STORE 32 0 RETURN")
    method("totalSupply")
    emit(f"{SUPPLY} 0 STORE 32 0 RETURN")
    for name, value in [("symbol", b"FMT"), ("name", b"Formal Token")]:
        method(name)
        # One unaligned word writes both the length at byte 63 and the
        # string at byte 64. Any payload of 1..31 bytes expands to 96 bytes.
        n = len(value)
        if not 1 <= n <= 31:
            raise ValueError("expected one short nonempty ABI string")
        packed = int.from_bytes(bytes([n]) + value, "big")
        emit(f"32 0 STORE {packed} {32+n} STORE MSIZE 0 RETURN")

    method("transfer")
    emit("4 LOAD DUP1 160 SHR @reject JUMPI CALLER ISZERO @invalidSender JUMPI")
    emit("CALLER 36 LOAD @move JUMP")

    method("transferFrom")
    # Stack from bottom to top at move: recipient, owner, amount.
    emit("36 LOAD 4 LOAD DUP2 DUP2 OR 160 SHR @reject JUMPI")
    emit("68 LOAD DUP1 ISZERO @zeroFrom JUMPI")
    # A positive allowance witnesses that both its endpoints are nonzero.
    emit("DUP2 0 STORE 1 32 STORE 64 0 KECCAK 32 STORE CALLER 0 STORE 64 0 KECCAK")
    emit("DUP1 SLOAD DUP1 NOT ISZERO @infinite JUMPI")
    emit("DUP3 DUP2 LT @lowAllowance JUMPI DUP3 SWAP1 SUB SWAP1 SSTORE @move JUMP")

    method("approve")
    emit("4 LOAD DUP1 160 SHR @reject JUMPI")
    emit("CALLER ISZERO @invalidApprover JUMPI DUP1 ISZERO @invalidSpender JUMPI")
    emit("CALLER 0 STORE 1 32 STORE 64 0 KECCAK 32 STORE")
    emit("DUP1 0 STORE 64 0 KECCAK 36 LOAD DUP1 0 STORE SWAP1 SSTORE")
    emit(f"CALLER {APPROVAL} log: DEST 32 0 LOG3 1 0 STORE 32 0 RETURN")

    emit("zeroFrom: DEST DUP2 ISZERO @invalidApprover JUMPI CALLER ISZERO @invalidSpender JUMPI")
    emit("move: DEST DUP3 ISZERO @invalidReceiver JUMPI DUP1 ISZERO @emitTransfer JUMPI")
    emit("DUP2 0 STORE 0 32 STORE 64 0 KECCAK DUP1 SLOAD")
    emit("DUP3 DUP2 LT @lowBalance JUMPI DUP4 DUP6 EQ @self JUMPI")
    emit("DUP3 SWAP1 SUB SWAP1 SSTORE DUP3 0 STORE 64 0 KECCAK DUP1 SLOAD DUP3 ADD SWAP1 SSTORE")
    emit(f"emitTransfer: DEST 0 STORE {TRANSFER} @log JUMP")
    emit("self: DEST POP POP @emitTransfer JUMP")
    emit("infinite: DEST POP POP @move JUMP")

    raw = code.link(table)
    return raw, {"labels": code.labels, "methods": entries, "table": table}


def constructor(raw):
    code = Image()
    code.emit("VALUE @reject JUMPI CALLER ISZERO @zero JUMPI")
    code.emit(f"{SUPPLY} DUP1 CALLER 0 STORE 64 0 KECCAK SSTORE 0 STORE")
    code.emit(f"CALLER 0 {TRANSFER} 32 0 LOG3")
    code.emit(f"{len(raw)} DUP1 @runtime 0 CODECOPY 0 RETURN")
    code.emit("zero: DEST 0xec442f05 0 STORE 36 28 REVERT reject: DEST 0 0 REVERT runtime:")
    return code.link() + raw, code.labels


def artifacts():
    raw, metadata = runtime()
    init, labels = constructor(raw)
    metadata["constructor"] = labels
    metadata["runtime_sha256"] = hashlib.sha256(raw).hexdigest()
    metadata["creation_sha256"] = hashlib.sha256(init).hexdigest()
    return {"token.creation.hex": "0x" + init.hex() + "\n", "token.runtime.hex": "0x" + raw.hex() + "\n",
            "token.json": json.dumps(metadata, indent=2) + "\n"}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="regenerate deployed images and PC map")
    args = parser.parse_args()
    for name, data in artifacts().items():
        path = HERE / name
        if args.write:
            path.write_text(data)
        elif data != path.read_text():
            raise ValueError("stale artifact " + name)


if __name__ == "__main__":
    main()
