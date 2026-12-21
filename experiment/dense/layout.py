"""Experimental storage backend for one directed address table. No publication path."""

from dataclasses import dataclass

from backend import bucket, fixed
from backend import fixed_update_image as image
from backend import fixed_updates as updates

U = 1 << 160
COUNTER = 3 * U
CAPACITY = (1 << 96) - 4


@dataclass(frozen=True)
class Layout:
    axis: str

    def __post_init__(self):
        if self.axis not in ("owner", "spender"):
            raise ValueError("expected owner or spender axis")

    def keys(self, owner, spender):
        major, minor = (owner, spender) if self.axis == "owner" else (spender, owner)
        return f"{major} 1 161 SHL OR", minor

    def read(self, emit, label):
        index, column = self.keys("4 LOAD", "36 LOAD")
        emit(f"{index} SLOAD DUP1 ISZERO @{label}.end JUMPI {column} OR SLOAD")

    def assign(self, emit, label, reject):
        index, column = self.keys("CALLER", "4 LOAD")
        emit(f"36 LOAD {index} SLOAD DUP1 @{label}.put JUMPI POP DUP1 ISZERO @{label}.empty JUMPI")
        # Store the base of the new row. Its high word is (old count + 4).
        # Reject exhaustion before any effects, even with an all-ones column.
        counter = "3 160 SHL"
        emit(
            f"{counter} SLOAD 4 ADD DUP1 96 SHR {reject} "
            f"3 DUP2 SUB {counter} SSTORE 160 SHL DUP1 {index} SSTORE"
        )
        emit(f"{label}.put: DEST {column} OR SSTORE @{label}.end JUMP {label}.empty: DEST POP")

    def spend(self, emit, label, reject, row):
        index, column = self.keys("4 LOAD", "CALLER")
        # The absent row denotes zero, so only a zero debit succeeds.
        emit(
            f"68 LOAD {index} SLOAD DUP1 @{label}.found JUMPI POP DUP1 {reject} "
            f"@{label}.end JUMP {label}.found: DEST {column} OR"
        )
        updates._spend_at_key(row, emit, reject)


@dataclass(frozen=True)
class Reads(fixed.PairGetters):
    layout: Layout

    def emit_pairs(self, arm, emit, *, arg, reject, fuse_widths, target=None, jump=False):
        if target or jump or arg != "4 LOAD":
            raise ValueError("expected a local getter")
        for name in self.pairs:
            arm(name, fixed.address_checks(["address", "address"], reject, fuse=fuse_widths))
            emit(f"{name}.start:")
            self.layout.read(emit, name)
            emit(f"{name}.end: DEST 0 STORE 32 0 RETURN")


class Writes(updates.Updates):
    def __init__(self, rows, layout):
        super().__init__(rows)
        self.layout = layout

    def emit(self, name, arm, emit, *, reject, done, event=None):
        row = self.rows[name]
        if "pairBase" not in row:
            return super().emit(name, arm, emit, reject=reject, done=done, event=event)
        arm(name, fixed.address_checks(row["types"], reject))
        emit(f"{name}.start:")
        if row["tests"]:
            self.layout.spend(emit, name, reject, row)
        else:
            self.layout.assign(emit, name, reject)
        emit(f"{name}.end: DEST")
        if row["tests"]:
            updates._pair_move(row["pairBase"], emit, reject)
        updates.emit_effects(dict(row, tests=[], writes=[]), emit, reject, done, event)


def compile_book(proposal, axis):
    """Use one dispatcher, event schedule and log layout across all variants."""
    plan, getters, writers, methods, _, remotes, sends, calls = proposal
    width = plan["width"]
    if (
        remotes
        or sends
        or calls
        or not isinstance(getters, fixed.PairGetters)
        or not 0 < width <= U
        or not getters.pairs
    ):
        raise ValueError("expected a local pair book")
    for row in writers.rows.values():
        if row.get("errors") or "probe" in row or row.get("pairBase", row.get("senderBase")) != width:
            raise ValueError("expected untyped local pair or move actions")
    if axis != "hash":
        layout = Layout(axis)
        getters = Reads(getters.rows, getters.pairs, layout)
        writers = Writes(list(writers.rows.values()), layout)
    table = image._catalogue(writers, getters, methods, list(methods), (), ())
    body, names = image._body(writers, getters, table, (), (), lock_local=False)
    # Keep all resolved PCs, including the boundaries of each storage operation.
    tags = [tag for tag, _, _ in table.values()]
    mode = bucket.choose(tags, False, sized_arms=True)
    stub = bucket.prefix(dict.fromkeys(tags, 0), None, mode, sized_arms=True)
    reject = bucket.table_miss(False, False)
    data, labels, targets = bucket.fixed_layout(body, table, stub, names, reject_pc=reject)
    head = bucket.prefix(targets, None, mode, sized_arms=True)
    if len(head) != len(stub) or len(data) > 24576:
        raise ValueError("invalid local image")
    return head + data[len(head) :], labels
