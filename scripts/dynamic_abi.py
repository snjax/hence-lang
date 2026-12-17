"""Emit bounded ABI readers and propose a Lean certificate for their actual bytes.

A parameter is None for a static slot or a byte limit for a dynamic one.
Offsets are relative to the tuple. The Lean side recomputes the entire list
of fields from the action declaration, including intervening scalar slots.
"""
import json

from segments import boundaries, segment


def fields(params):
    for i, cap in enumerate(params):
        if cap is None:
            continue
        if type(cap) is not int or not 0 <= cap < 1 << 64:
            raise ValueError("expected a string limit fitting 64 bits")
        yield 32 * i, cap


def emit(put, params, reject="reject"):
    fail = f"@{reject} JUMPI"
    for pos, cap in fields(params):
        put(f"{4+pos} LOAD DUP1 64 SHR {fail} 4 ADD DUP1 LOAD DUP1 {cap} LT {fail}")
        put(f"SWAP1 32 ADD SWAP1 DUP2 DUP2 ADD SIZE LT {fail}")


def blocks(code, entry, reader, params):
    """Locate the entry jump and three conditional branches per field.
    Skip PUSH literals, reject truncated paths and never scan across effects.
    The instruction lemmas, including destination validity, come from segment.
    """
    heads = list(boundaries(code))
    if heads[-1] != len(code) or entry not in heads or reader not in heads:
        raise ValueError("invalid instruction boundary")
    ends = dict(zip(heads, heads[1:]))
    fees, chunks = {}, []

    def take(name, pc, op, stack):
        start = pc
        while pc in ends and code[pc] != op:
            if code[pc] in (0, 0x56, 0x57) or code[pc] >= 0xa0:
                break
            pc = ends[pc]
        if pc not in ends or code[pc] != op:
            raise ValueError(f"missing branch for {name}")
        stop = ends[pc]
        chunks.append(segment(name, start, stop, " ".join(stack), code=code, fees=fees))
        return stop

    take("entry", entry, 0x56, [])
    # The jump's real target must unify with the first reader's input in Lean.
    pc, stack = reader, []
    for i, _ in enumerate(fields(params)):
        pc = take(f"offset{i}", pc, 0x57, stack)
        pc = take(f"size{i}", pc, 0x57, ["d", *stack])
        pc = take(f"end{i}", pc, 0x57, ["n", "o", *stack])
        # Segment names have to be alphabetic. Distinct names preserve aliases.
        stack[:0] = ["u" * (i+1), "x" * (i+1)]
    return pc, sum(fees.values()), "\n".join(chunks)


def _guard(code, pc, reject, names, cases, spec, writer):
    # RETURNDATASIZE needs a real call frame. The generator handles all
    # the instructions on each side, including the comparison and branch.
    heads = [p for p in boundaries(code) if pc <= p < len(code)]
    size = next((p for p in heads if code[p] == 0x3d), None)
    branch = next((p for p in heads if code[p] == 0x57), None)
    if size is None or branch is None or size >= branch:
        raise ValueError("missing return size or caller guard")
    args = " ".join(names)
    head = segment("status", pc, size, "ok " + args, ["*"], code=code)
    tail = segment("guardCaller", size+1, branch+1, "n z f " + args, ["*"], code=code)
    link = "" if not writer else f"""
def InstalledWrites (image : EVM.Bytes) : Prop :=
  Dynamic.InstalledWrites {spec} {branch+1} storageEffect storageBudget

theorem installedWrites : InstalledWrites code := by
  have guardProof := installedGuard
  unfold InstalledGuard at guardProof
  exact Dynamic.linkWrites guardProof writes

attribute [irreducible] InstalledWrites
"""
    return head + "\n" + tail, f"""
def InstalledGuard (image : EVM.Bytes) : Prop :=
  Dynamic.InstalledGuard {spec} {branch+1}

theorem installedGuard : InstalledGuard code := by
  have request := installedQuery
  unfold InstalledQuery at request
  refine Dynamic.linkGuard (reject := {reject}) request (by decide +kernel) (by decide +kernel) ?_
  constructor
  · intro i e s ok xs m len
    change xs.length = {len(names)} at len
{cases}
    subst xs
    exact Arguments.status i e s ok {args} m
  · decide +kernel
  · intro i e s ok n xs m len room
    change xs.length = {len(names)} at len
{cases}
    subst xs
    exact Arguments.guardCaller i e s n 32 (flag (ok = 0)) {args} m room
  · constructor <;> decide +kernel

attribute [irreducible] InstalledGuard
""" + link


def _query(method, action, code, pc, price, count, query, caller_reject, writer):
    name, signature, key = query
    if type(key) is not int or not 0 <= key < 2**256:
        raise ValueError("expected a storage key")
    load = next((p for p in boundaries(code) if pc <= p < len(code) and code[p] == 0x54), None)
    if load is None or code[load:load+3] != b"\x54\x5a\xfa":
        raise ValueError("missing SLOAD GAS STATICCALL")
    names = ["u" * (i+1) for i in range(2*count)]
    fees, memories = {}, {}
    path = segment("prepareQuery", pc, load, " ".join(names), code=code, fees=fees, memories=memories)
    # Match an arbitrary stack of the certified width. No assumption about
    # the relative offsets, aliasing or contents of the strings is needed.
    cases = "\n".join(f"    rcases xs with _|⟨{n},xs⟩ <;> simp at len" for n in names)
    field = json.dumps(name, ensure_ascii=False)
    fee = fees["prepareQuery"]
    spec = (f"image (Accepts .{method}) {action} {field} {signature}\n"
            f"    {key} (price .{method} + {price}) {fee} {load+1}")
    guard = ""
    if caller_reject is not None:
        fragments, guard = _guard(code, load+3, caller_reject, names, cases, spec, writer)
        path += "\n" + fragments
        if writer:
            guard += f"""
def readCost := price .{method} + {price}
def setupCost : Nat := {fee}
"""
    return path, f"""
def InstalledQuery (image : EVM.Bytes) : Prop :=
  Dynamic.InstalledQuery {spec}

theorem installedQuery : InstalledQuery code := by
  refine Dynamic.linkQuery (load := {load}) (mem := {memories["prepareQuery"]})
    ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩ arguments ?_
  constructor
  · intro i e s xs len
    change xs.length = {len(names)} at len
{cases}
    subst xs
    exact Arguments.prepareQuery i e s {' '.join(names)}
  all_goals decide +kernel

attribute [irreducible] InstalledQuery
""" + guard


def render(namespace, method, action, code, entry, reader, params, *, query=None, caller_reject=None, writer=None):
    """Compose machine paths with Dynamic.field, for indexed ABI dispatchers."""
    parts = list(fields(params))
    if not parts:
        raise ValueError("no dynamic ABI fields")
    stop, cost, paths = blocks(code, entry, reader, params)
    shape = ", ".join(f"⟨{pos},{cap}⟩" for pos, cap in parts)
    proof, args = [], ""
    for i, (pos, cap) in enumerate(parts):
        n, x = f"n{i}", f"x{i}"
        proof += [
            f"  refine Dynamic.field (pos := {pos}) (cap := {cap}) step{i} rejectValid (by simp) (by decide)",
            f"    (Arguments.offset{i} i e s{args}) (fun d => Arguments.size{i} i e s d{args})",
            f"    (fun n o => Arguments.end{i} i e s n o{args}) ?_",
            f"  intro {n} {x} step{i+1}",
        ]
        args = f" {n} {x}" + args
    proof.append(f"  exact Dynamic.done step{len(parts)}")
    body = "\n".join(proof)
    extra = ""
    if writer and caller_reject is None:
        raise ValueError("writer requires caller guard")
    if caller_reject is not None and query is None:
        raise ValueError("caller guard requires a query")
    if query:
        setup, extra = _query(method, action, code, stop, cost, len(parts), query, caller_reject, writer)
        paths += "\n" + setup
    module = "CallerGuard" if caller_reject is not None else "DynamicQuery" if query else "DynamicFrame"
    if writer:
        module = f"GuardedWriter\nimport {writer}"
    return f"""-- Generated by scripts/dynamic_abi.py
import {namespace}.Dispatch
import FormalEVM.Proof.Blocks
import FormalEVM.Proof.MemOps
import FormalEVM.IR.Auto.{module}

namespace {namespace}
open EVM IR.Auto
set_option maxRecDepth 16000
set_option maxHeartbeats 1300000

namespace Arguments
{paths}
end Arguments

def Arguments (image : EVM.Bytes) : Prop :=
  ∀ (i : EVM.Input) (e : EVM.Storage.Env) (s : EVM.Storage.State), Accepts .{method} i →
    Dynamic.Checked image i e s {stop} (price .{method} + {cost})
      (Dynamic.fields {action}.params) []

def InstalledArguments (image : EVM.Bytes) : Prop :=
  Dynamic.Installed image (Accepts .{method}) {stop} (price .{method} + {cost})
    (Dynamic.fields {action}.params)

attribute [local irreducible] Dynamic.Checked Dynamic.Outcome EVM.read

theorem arguments : Arguments code := by
  intro i e s h
  have head := enter h e s
  rw [show body .{method} = {entry} by decide +kernel] at head
  have step0 := Storage.join head (Arguments.entry i e s)
  rw [show Dynamic.fields {action}.params = [{shape}] by decide +kernel]
{body}

theorem installedArguments : InstalledArguments code := Dynamic.install arguments

-- Prevent unification from normalizing the installed program and its dynamic stack.
attribute [irreducible] InstalledArguments
{extra}
end {namespace}
"""
