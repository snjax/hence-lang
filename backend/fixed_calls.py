"""Untrusted Fixed helper lowering. Recheck requests and replies on the linked bytes.

The scratch window [0,128) holds a right-aligned selector and up to three
argument words. Amounts arrive on the stack, addresses from CALLER/ADDRESS.
"""
from dataclasses import dataclass, replace
import json

if __package__:
    from . import fixed
else:
    import fixed

ADDRESS = {"sender": "CALLER", "self": "ADDRESS"}


@dataclass(frozen=True)
class Call:
    slot: int
    tag: int
    args: tuple[str, ...]
    policy: str

    def __post_init__(self):
        if type(self.slot) is not int or not 0 <= self.slot < 2**256:
            raise ValueError("invalid target slot")
        if type(self.tag) is not int or not 0 <= self.tag < 2**32:
            raise ValueError("invalid external selector")
        if self.policy not in ("word", "true", "optional"):
            raise ValueError("unknown reply policy")
        if len(self.args) > 3 or any(a not in ("self", "sender", "amount") for a in self.args):
            raise ValueError("unsupported scratch layout")
        if self.args.count("amount") != int(self.policy != "word"):
            raise ValueError("expected one amount per write and none for reads")

    @classmethod
    def parse(cls, data):
        return cls(data["slot"], data["tag"], tuple(data["args"]), data["policy"])

    @property
    def size(self):
        return 4 + 32 * len(self.args)

    @property
    def addresses(self):
        return " ".join(f"{ADDRESS[a]} {32*i} STORE" for i, a in enumerate(self.args, 1)
                        if a != "amount")

    @property
    def amount(self):
        return 32 * (1 + self.args.index("amount"))

    def read(self, label, *, jump=None):
        """Either [ret] with a fixed slot, or [slot,ret] falling through to STATICCALL."""
        if self.policy != "word":
            raise ValueError("expected a read")
        start = f"{label}: DEST {self.tag:#010x} 0 STORE {self.addresses}"
        if jump is not None:
            return f"{start} 32 0 {self.size} 28 {self.slot} SLOAD @{jump} JUMP"
        return f"{start} SLOAD 32 SWAP1 0 SWAP1 {self.size} SWAP1 28 SWAP1"

    def send(self, label, *, ack=None):
        """[slot,amount,ret]. Keep target for the shared optional return check."""
        if self.policy != "optional":
            raise ValueError("expected an optional acknowledgment")
        finish = f" @{ack} JUMP" if ack is not None else ""
        return (f"{label}: DEST SLOAD SWAP1 {self.amount} STORE {self.tag:#010x} 0 STORE "
                f"{self.addresses} 32 0 {self.size} 28 0 DUP6 GAS CALL{finish}")


def _single(items, policy, result):
    row, = items
    op = Call.parse(row["call"])
    if op.policy != policy or row["result"] != result or row["meter"] is not None:
        raise ValueError("unexpected external helper result")
    return op


def _indexed(rows):
    """Each index passed by the caller is already a physical target slot."""
    if not rows:
        raise ValueError("missing indexed helper")
    common = Call.parse(rows[0]["call"])
    for index, row in enumerate(rows):
        call = Call.parse(row["call"])
        if call.slot != index or call != replace(common, slot=index):
            raise ValueError("indexed targets must share one call layout and use slot i")
    return common


@dataclass(frozen=True)
class Group:
    """One strict query, strict writes sharing a layout, and indexed asset helpers."""
    reader: tuple[str, Call]
    writes: tuple[tuple[str, Call], ...]
    query: Call
    pay: Call
    pull: Call
    measured: tuple[int, ...]
    count: int

    @classmethod
    def parse(cls, data, *, reader, writes):
        first, *others, queries, payouts, credits = data
        strict = tuple((label, _single(items, "true", "unit"))
                       for label, items in zip(writes, others, strict=True))
        if not strict or any(c.args != strict[0][1].args or c.slot != strict[0][1].slot
                             for _, c in strict):
            raise ValueError("shared writes must agree on target and argument layout")
        query, pay, pull = map(_indexed, (queries, payouts, credits))
        measured = []
        for i, (q, p, c) in enumerate(zip(queries, payouts, credits, strict=True)):
            _single([q], "word", "word")
            _single([p], "optional", "unit")
            if c["result"] == "amount":
                _single([c], "optional", "amount")
            elif c["result"] == "delta" and pull.policy == "optional" and c["meter"] == q["call"]:
                measured.append(i)
            else:
                raise ValueError("expected amount or a checked difference of the same query")
        return cls((reader, _single(first, "word", "word")), strict, query, pay, pull,
                   tuple(measured), len(queries))

    def lookup(self, slot, tag):
        """Bind only strict nullary queries for this exact (target,selector)."""
        name, op = self.reader
        if (slot, tag, ()) != (op.slot, op.tag, op.args):
            raise ValueError("no matching nullary word query")
        return name

    def check_series(self, series):
        if ((self.query.tag, self.query.args) != (series.tag, (series.arg,)) or
                (self.pay.tag, self.pay.args) != (series.payer, ("sender", "amount"))):
            raise ValueError("indexed helpers disagree with series")

    def emit(self, emit, *, reject, call, query, pay, pull, collect, shared):
        name, reader = self.reader
        emit(reader.read(name, jump="read"))
        emit(self.query.read(query))
        emit(f"read: DEST GAS STATICCALL ISZERO {reject} RETURNDATASIZE 32 XOR {reject} "
             "0 MLOAD SWAP1 JUMP")
        emit(self.pay.send(pay, ack="coinReply"))
        emit(self.pull.send(pull))
        emit(f"coinReply: DEST ISZERO {reject} POP RETURNDATASIZE ISZERO @ack JUMPI @truth JUMP")
        for i, (name, op) in enumerate(self.writes):
            jump = f" @{shared} JUMP" if i + 1 < len(self.writes) else ""
            emit(f"{name}: DEST {op.tag:#010x}{jump}")
        op = self.writes[0][1]
        emit(f"{shared}: DEST 0 STORE {op.amount} STORE {op.addresses} "
             f"32 0 {op.size} 28 0 {op.slot} SLOAD GAS CALL")
        emit(f"ISZERO {reject} truth: DEST RETURNDATASIZE 32 XOR {reject} "
             f"0 MLOAD 1 XOR {reject} ack: DEST JUMP")
        # [index,amount,ret] -> [received]. Snapshot only on measured paths.
        emit(f"{collect}: DEST")
        for k, i in enumerate(self.measured):
            emit(f"DUP1 {i} EQ @measure{k or ''} JUMPI")
        emit(f"DUP2 SWAP2 SWAP1 @taken SWAP2 SWAP1 @{pull} JUMP taken: DEST SWAP1 JUMP")
        for k, i in enumerate(self.measured):
            suffix = str(k) if k else ""
            emit(f"measure{suffix}: DEST POP {call(query, 'before'+suffix, str(i))} "
                 f"SWAP1 @pulled{suffix} SWAP1 {i} @{pull} JUMP pulled{suffix}: DEST")
            emit(f"{call(query, 'after'+suffix, str(i))} SUB! SWAP1 JUMP")


def load(module, name, *, reader, writes):
    fixed.validate_names(module, name)
    fixed._lake("build", module)
    source = f"import {module}\n#eval IO.println (Lean.toJson {name}).compress\n"
    rows = json.loads(fixed._lake("env", "lean", "--stdin", source=source))
    return Group.parse(rows, reader=reader, writes=writes)
