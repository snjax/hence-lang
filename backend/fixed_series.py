"""Untrusted Fixed lowering for shared word reads and conditional payments.

The caller owns the ABI, transient lock, strict STATICCALL return check
and payment acknowledgment (success with empty output or one true word).
Replay still has to recover each linked path and match it against the DSL.
"""
from dataclasses import dataclass
import json

if __package__:
    from . import fixed
else:
    import fixed


INFERENCE = "FormalEVM.IR.Auto.InferSeries"


def _load(module, expr):
    fixed._lake("build", module, INFERENCE)
    source = (f"import {module}\nimport {INFERENCE}\nset_option maxHeartbeats 2800000\n"
              f"#eval IO.println (Lean.toJson ({expr})).compress\n")
    return Series.parse(json.loads(fixed._lake("env", "lean", "--stdin", source=source)))


def load(module, methods, indices, storage):
    """Compile selected endpoints directly or use load_plans for a named projection."""
    fixed.validate_names(module, methods, storage)
    indices = list(indices)
    if any(type(i) is not int or i < 0 for i in indices):
        raise ValueError("expected static method indices")
    return _load(module, f"infer_series {methods} selecting {indices} using {storage}")


def load_plans(module, name):
    fixed.validate_names(module, name)
    return _load(module, name)


def _tag(value):
    if type(value) is not int or not 0 <= value < 2**32:
        raise ValueError("invalid series selector")
    return value


def _slot(key):
    if type(key) is not int or not 0 <= key < 2**256:
        raise ValueError("invalid series storage slot")
    return key


@dataclass(frozen=True)
class Row:
    name: str
    owner: int | None
    pairs: tuple[tuple[int, int], ...]  # target, then subtraction operand or snapshot destination
    pays: bool


@dataclass(frozen=True)
class Series:
    tag: int
    arg: str
    rows: tuple[Row, ...]
    payer: int | None

    @classmethod
    def parse(cls, data):
        if not data:
            raise ValueError("empty series")
        tag, arg = _tag(data[0]["tag"]), data[0]["arg"]
        if arg not in ("self", "sender"):
            raise ValueError("invalid series peer")
        rows = []
        payer = None
        for item in data:
            if _tag(item["tag"]) != tag or item["arg"] != arg:
                raise ValueError("series must share a peer interface")
            name, owner = item["name"], item["owner"]
            if not name or any(row.name == name for row in rows):
                raise ValueError("expected distinct endpoint names")
            pairs = tuple((_slot(a), _slot(b)) for a, b in item["pairs"])
            if not pairs:
                raise ValueError("expected at least one read")
            pays = item.get("payer") is not None
            if pays:
                _slot(owner)
                method = _tag(item["payer"])
                if payer is not None and method != payer:
                    raise ValueError("series must share a payment interface")
                payer = method
            elif owner is None:
                a, b = pairs[0]
                if any(pair != (a + i, b + i) for i, pair in enumerate(pairs)):
                    raise ValueError("indexed series requires contiguous targets and operands")
            else:
                _slot(owner)
                # Writes are issued immediately while the gate is held. A
                # subsequent read must still load its target from entry state.
                written = set()
                for target, output in pairs:
                    if target in written or output in written:
                        raise ValueError("overlapping series update")
                    written.add(output)
            rows.append(Row(name, owner, pairs, pays))
        return cls(tag, arg, tuple(rows), payer)

    def emit_reader(self, emit, *, reader):
        """Provide [slot, ret] -> [value] by falling through into the shared reader."""
        address = "ADDRESS" if self.arg == "self" else "CALLER"
        emit(f"{reader}: DEST {self.tag:#010x} 0 STORE {address} 32 STORE "
             f"SLOAD 32 SWAP1 0 SWAP1 36 SWAP1 28 SWAP1")

    def emit_payer(self, emit, *, payer, ack):
        """Issue [slot, amount, ret] through the empty-or-true continuation."""
        if self.payer is None:
            raise ValueError("no inferred payment interface")
        emit(f"{payer}: DEST SLOAD SWAP1 64 STORE {self.payer:#010x} 0 STORE CALLER 32 STORE "
             f"32 0 68 28 0 DUP6 GAS CALL @{ack} JUMP")

    def emit(self, arm, emit, *, reader, arg, reject, reply, done, sites=None,
             payer=None, skip=None, sent=None):
        """Use the host's checked subtraction and action epilogue."""
        if self.payer is not None and not payer:
            raise ValueError("missing series payment helper")
        if (skip or sent) and sum(row.pays for row in self.rows) > 1:
            raise ValueError("multiple payment actions require separate branch labels")
        if sites is None:
            sites = tuple(row.name + ".back" for row in self.rows)
        for row, site in zip(self.rows, sites, strict=True):
            arm(row.name)
            if row.owner is None:
                target, operand = row.pairs[0]
                src = f"{arg} {target} ADD" if target else arg
                dst = f"{arg} {operand} ADD" if operand else arg
                emit(f"{len(row.pairs)} {arg} LT ISZERO {reject} {dst} SLOAD "
                     f"@{site} {src} @{reader} JUMP {site}: DEST SUB! {reply}")
            else:
                emit(f"{row.owner} SLOAD CALLER XOR {reject}")
                for i, (target, slot) in enumerate(row.pairs):
                    call = f"@{site}{i} {target} @{reader} JUMP {site}{i}: DEST"
                    if row.pays:
                        zero = f"{skip or site + '.zero'}{i}"
                        after = f"{sent or site + '.paid'}{i}"
                        emit(f"{slot} SLOAD {call} SUB! DUP1 ISZERO @{zero} JUMPI "
                             f"@{after} SWAP1 {target} @{payer} JUMP {zero}: DEST POP {after}: DEST")
                    else:
                        emit(f"{call} {slot} SSTORE")
                emit(done)
