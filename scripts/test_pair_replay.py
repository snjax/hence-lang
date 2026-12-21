"""Replay local pair updates lifted from two mixed contracts and compiler mutations."""
from copy import deepcopy
from dataclasses import replace
from unittest.mock import patch

import fixed_views as v
from backend import checked


SMALL = """import Hence.DSL.Fixed.Balances
import Hence.DSL.Fixed.Peer
open Hence DSL.Fixed DSL.Fixed.Concise DSL.Fixed.Peer

interface Collateral {
  external transferFrom(address, address, uint256) : bool
}

contract Tickets (s, msg) {
  state permits : Nat[address, address]
  state asset : address
  state tickets : Nat[address]
  state issued : Nat
  invariant sumsTo s.tickets s.issued

  constructor() => return { asset := msg.sender }
  external spend(owner : address, dst : address, n : uint256) =>
    update s { permits[owner, msg.sender] -= n, tickets[dst] += n, tickets[owner] -= n }
  view budget(who : address, delegate : address) : uint256 => s.permits who delegate
  external deposit(n : uint256) => do
    requireTrue s.asset Collateral.transferFrom(msg.sender, msg.self, n)
    update s { tickets[msg.sender] += n, issued += n }
  external grant(delegate : address, n : uint256) =>
    update s { permits[msg.sender, delegate] = n }
}
"""

MODULE = "IR.Auto.Batch.PairWrites"
TACTIC = "replay_pair_updates slots with events using [scalarSlots, accountBase, pairBase]"


def regression(ns, program, grant, spend, unlimited):
    source = v._prelude(ns, program)
    plan, getters, updates, methods, _, remotes, sends, _ = v.propose(source, ns)
    pair_ids = {name: i for i, name in enumerate(methods)
                if "pairBase" in updates.rows.get(name, {})}
    assert set(pair_ids) == {grant, spend}
    assert updates.rows[spend]["tests"][0][0] == ("subFinite" if unlimited else "sub")

    def compile_image(actions=updates, *, compact=False, fuse=False, indexed=False, pairs=False,
                      size_keys=False, expected=100, skip=False, invert=False, early=False):
        return v.fixed_update_image.compile_runtime(
            actions, getters=getters, methods=methods, order=list(methods),
            remotes=list(v.fixed_remote.plans(remotes)), sends=sends,
            expected_calls=expected, creation_plan=plan, compact_debits=compact,
            fuse_widths=fuse, compact_indexed=indexed, compact_pairs=pairs, size_keys=size_keys,
            skip_unlimited=skip, invert_max=invert, early_allowance=early)

    def trace(image, name):
        i = pair_ids[name]
        assert i in image.action_indices
        return v.lift.guarded(image.code, image.body_pc[i], arithmetic=True, memory_arithmetic=True)

    image = compile_image()
    traces = {name: trace(image, name) for name in pair_ids}
    assert all(".hashPair" in t for t in traces.values())
    assert traces[spend].count(".calc .sub ") == 2 and traces[spend].count(".calc .add ") == 1
    prop = "obligations (PairWrites.Implements events slots pairBase)"
    methods_ref = f"_root_.{ns}.methods"
    request = f"""import Hence.{MODULE}
{source}
namespace Hence.FixedRequest
open EVM IR DSL.Fixed IR.Auto IR.Auto.Batch IR.Auto.FrameProof
set_option maxHeartbeats 4000000
set_option maxRecDepth 64000

def changes : List WidthGuard.Trace := [{', '.join(traces.values())}]
theorem model : {prop} (pick {methods_ref} {list(pair_ids.values())}) changes := by
  {TACTIC}
#print axioms model
"""

    def reject(label, name, changed):
        # Require a different, well-typed trace from an executable image.
        # Syntax, import or elaboration failures outside the tactic fail this test.
        path = trace(changed, name)
        assert changed.code != image.code and path != traces[name]
        return f"""
def {label} : List WidthGuard.Trace := [{path}]
example : {prop} (pick {methods_ref} [{pair_ids[name]}]) {label} ∨ True := by
  fail_if_success (left; {TACTIC}; done)
  exact Or.inr True.intro
"""

    # Keep the DSL fixed. Recompile with the hash arguments swapped, the
    # credit replaced by another debit, and the other allowance policy.
    key = v.fixed.pair_key
    with patch.object(v.fixed, "pair_key", lambda x, y, **kw: key(y, x, **kw)):
        request += reject("wrongKey", grant, compile_image())
    with patch.dict(checked.GUARDS, {"ADD!": checked.GUARDS["SUB!"]}):
        request += reject("wrongCredit", spend, compile_image())
    swapped = deepcopy(updates)
    swapped.rows[spend]["tests"][0][0] = "sub" if unlimited else "subFinite"
    request += reject("wrongPolicy", spend, compile_image(swapped))
    sized = compile_image(compact=True, fuse=True, indexed=True, pairs=True, size_keys=True)
    paths = [trace(sized, name) for name in pair_ids]
    assert all(t.count(".msize") >= 3 for t in paths)
    request += f"""
def sizedFlows : List WidthGuard.Trace := [{', '.join(paths)}]
theorem sizedKeys : {prop} (pick {methods_ref} {list(pair_ids.values())}) sizedFlows := by
  {TACTIC}
#print axioms sizedKeys
"""
    # Keep MSIZE but shift by one bit too little, changing the key space.
    pc = sized.code.index(bytes.fromhex("2059609b1b17"), sized.body_pc[pair_ids[grant]]) + 3
    wrong = replace(sized, code=sized.code[:pc] + bytes([154]) + sized.code[pc+1:])
    request += reject("wrongSizeShift", grant, wrong)
    fused = compile_image(fuse=True)
    path = trace(fused, spend)
    assert path.startswith("⟨[⟨.pair 4 36,160⟩]")
    request += f"""
def fused : List WidthGuard.Trace := [{path}]
theorem combined : {prop} (pick {methods_ref} [{pair_ids[spend]}]) fused := by
  {TACTIC}
#print axioms combined
"""
    # Change only the second argument offset in the actual fused guard.
    # The check now accepts a dirty second address and must fail replay.
    pc = fused.body_pc[pair_ids[spend]]
    assert fused.code[pc+4] == 36
    wrong = replace(fused, code=fused.code[:pc+4] + bytes([4]) + fused.code[pc+5:])
    request += reject("missingWidth", spend, wrong)
    if v.fixed_updates.indexed_log(updates.rows[spend]):
        branched = compile_image(compact=True, fuse=True, indexed=True, pairs=True, size_keys=True, skip=True)
        branch = trace(branched, spend)
        assert ".branch " in branch and branch.count(".store") == 5
        request += f"""
def branching : List WidthGuard.Trace := [{branch}]
theorem waived : {prop} (pick {methods_ref} [{pair_ids[spend]}]) branching := by
  {TACTIC}
#print axioms waived
"""
        # Change the wraparound test to exempt MAX - 1 instead of MAX.
        pc = branched.code.index(bytes.fromhex("805480600101"), branched.body_pc[pair_ids[spend]]) + 4
        wrong = replace(branched, code=branched.code[:pc] + b"\x02" + branched.code[pc+1:])
        request += reject("wrongWaiver", spend, wrong)
        for skip, label in ((False, "inverseMask"), (True, "inverseBranch")):
            inverse = compile_image(compact=True, fuse=True, indexed=True, pairs=True,
                                    size_keys=True, skip=skip, invert=True)
            path = trace(inverse, spend)
            assert ".inv" in path and (".branch " in path) == skip
            request += f"""
def {label} : List WidthGuard.Trace := [{path}]
theorem {label}Ok : {prop} (pick {methods_ref} [{pair_ids[spend]}]) {label} := by
  {TACTIC}
#print axioms {label}Ok
"""
            pc = inverse.code.index(bytes.fromhex("80548019"), inverse.body_pc[pair_ids[spend]]) + 3
            wrong = replace(inverse, code=inverse.code[:pc] + b"\x15" + inverse.code[pc+1:])
            request += reject("wrong" + label, spend, wrong)
        early = compile_image(compact=True, fuse=True, indexed=True, pairs=True,
                              size_keys=True, invert=True, early=True)
        path = trace(early, spend)
        assert path.index(".deny ") < path.index(".inv")
        request += f"""
def earlyPath : List WidthGuard.Trace := [{path}]
theorem earlyOk : {prop} (pick {methods_ref} [{pair_ids[spend]}]) earlyPath := by
  {TACTIC}
#print axioms earlyOk
"""
        # These mutations still decode. Reject comparing the wrong operands, or
        # waiving the debit at the wrong allowance.
        for label, needle, index, opcode in (
                ("reversedEarlyGuard", "8054828110", 4, 0x11),
                ("wrongAmount", "8054828110", 2, 0x81),
                ("wrongMask", "80195f108304", 1, 0x15)):
            pc = early.code.index(bytes.fromhex(needle), early.body_pc[pair_ids[spend]]) + index
            wrong = replace(early, code=early.code[:pc] + bytes([opcode]) + early.code[pc+1:])
            request += reject(label, spend, wrong)
        compact = compile_image(compact=True)
        short = trace(compact, spend)
        assert short.count(".deny ") == short.count(".binary .sub") == 2
        request += f"""
def short : List WidthGuard.Trace := [{short}]
theorem compact : {prop} (pick {methods_ref} [{pair_ids[spend]}]) short := by
  {TACTIC}
#print axioms compact
"""
        # Replace each unsigned underflow check by the opposite comparison.
        # The syntactically valid raw operations still have to match the DSL.
        debit = v.fixed_updates._debit
        with patch.object(v.fixed_updates, "_debit", lambda r, c, **opts: debit(r, c, **opts).replace(" LT ", " GT ")):
            request += reject("wrongDebit", spend, compile_image(compact=True))
        indexed = compile_image(compact=True, fuse=True, indexed=True, pairs=True)
        paths = {name: trace(indexed, name) for name in pair_ids}
        assert ".go " in paths[grant] and ".binary .div" in paths[spend]
        assert all(".push 1 156" in t for t in paths.values())
        request += f"""
def indexedFlows : List WidthGuard.Trace := [{', '.join(paths.values())}]
theorem joined : {prop} (pick {methods_ref} {list(pair_ids.values())}) indexedFlows := by
  {TACTIC}
#print axioms joined
"""
        # Mutate the condition, stack depth and bit separating the tables.
        # All still decode, but none implements the required transition.
        for label, name, needle, offset, byte in (
                ("reversedMask", spend, "806001015f108304", 5, 0x11),
                ("wrongSpender", grant, "858352835f20", 0, 0x84),
                ("wrongShift", grant, "2083609c1b17", 3, 155)):
            pc = indexed.code.index(bytes.fromhex(needle), indexed.body_pc[pair_ids[name]]) + offset
            wrong = replace(indexed, code=indexed.code[:pc] + bytes([byte]) + indexed.code[pc+1:])
            request += reject(label, name, wrong)
    # The no-log contract exercises a different table, keys and mask
    # expression from the compact log layouts. Replay its literal keys,
    # then change the separating bit without changing the PUSH width.
    if not v.fixed_updates.indexed_log(updates.rows[spend]):
        hot = compile_image(indexed=True, expected=100_000)
        paths = [trace(hot, name) for name in pair_ids]
        assert all(".push 21 " in t and ".shl" not in t for t in paths)
        request += f"""
def literalFlows : List WidthGuard.Trace := [{', '.join(paths)}]
theorem literals : {prop} (pick {methods_ref} {list(pair_ids.values())}) literalFlows := by
  {TACTIC}
#print axioms literals
"""
        pc = hot.code.index(bytes.fromhex("207402" + "00"*20 + "17"), hot.body_pc[pair_ids[grant]]) + 2
        wrong = replace(hot, code=hot.code[:pc] + b"\x01" + hot.code[pc+1:])
        request += reject("wrongMask", grant, wrong)
    return request + "end Hence.FixedRequest\n"


def main():
    pool = v.fixed.ROOT / "examples/fixed/SharePool.lean"
    program = pool.read_text()
    v.build_modules(*v.MIXED, *v.address_modules(program), MODULE)
    for args in ((pool.stem, program, "approve", "transferFrom", True),
                 ("Tickets", SMALL, "grant", "spend", False)):
        source = regression(*args)
        result = v.fixed._lake("env", "lean", "--trust=0", "--stdin", source=source)
        assert "sorryAx" not in result, result
        print(f"{args[0]} replayed both pair updates and rejected mutated traces.")


if __name__ == "__main__":
    main()
