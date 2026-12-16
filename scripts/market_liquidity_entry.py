"""Replay storage-dependent LP guard trees, before any acquisition or price."""
import json
from textwrap import indent

from market_trades import guards

MODULE = "FormalEVM.IR.Auto.ServiceLiquidityEntry"
RESOLUTION = "FormalEVM.IR.Auto.ServiceLiquidityResolution"
LOCKS = ("acquireFirst", "acquireAdd", "acquireRemove")


def claim(plan, labels, *, resolved=False):
    lp = plan["liquidity"]
    names = " ".join(json.dumps(lp[branch]["name"]) for branch in ("issue", "burn"))
    locks = " ".join(str(labels[name]) for name in LOCKS)
    kind = "Resolution" if resolved else "Certificate"
    return (f"IR.Auto.ServiceLiquidityEntry.{kind} raw DSL.Exchange.Full.imports code plan targets "
            f"{labels['receive']} gates readers {locks} {names}")


def _blocks(code, start, stop, ops):
    """Return symbolic instructions and their exact byte predicates, split at JUMPI."""
    if not 0 <= start < stop <= len(code):
        raise ValueError("invalid LP guard interval")
    by_opcode = {byte: name for name, (byte, _) in ops.items()} | {0x54: "slot", 0x1b: "shl"}
    costs = {byte: fee for byte, fee in ops.values()} | {0x54: 2100, 0x1b: 3}
    pc, span, steps, gas = start, [], [], 0
    while pc < stop:
        byte = code[pc]
        pc += 1
        fact = "facts" + ".2" * len(span) + ".1"
        if 0x60 <= byte <= 0x7f:
            gas += 3
            width = byte - 0x5f
            value = int.from_bytes(code[pc:pc+width], "big")
            pc += width
            span.append(f".lit {width} {value}")
            step = (f"WarmPath.immediate {width} {value} {fact}.1 {fact}.2 "
                    "(by decide) (by decide)")
        else:
            if byte not in by_opcode:
                raise ValueError(f"unsupported LP guard instruction at {pc-1}")
            op = by_opcode[byte]
            gas += costs[byte]
            span.append(f".op {byte}")
            if op == "slot":
                steps.append(f"refine WarmPath.slot {fact} (by simp) (by decide) ?_")
                continue
            step = f"{'WarmPath' if op == 'shl' else 'ReadPath'}.{op} {fact}"
            if op == "branch":
                step += " (by rw [destinations]; decide)"
        steps.append(f"refine WarmPath.step ({step} (by simp)) (by decide) ?_")
        if byte == 0x57:
            yield start, span, steps, gas
            start, span, steps, gas = pc, [], [], 0
    if span or pc != stop:
        raise ValueError("LP guard block must finish with JUMPI")


def _tree(name, checks, block, yes=("exact WarmPath.done", 0), no=("exact WarmPath.done", 0)):
    pc, span, steps, gas = block
    checks.append(f"theorem {name}_bytes : IR.Region.sees code {pc} [{', '.join(span)}] "
                  "= true := by native_decide")
    return "\n".join([f"have facts := {name}_bytes",
                      "simp only [IR.Region.sees, Bool.and_eq_true, decide_eq_true_eq] at facts",
                      *steps, "refine WarmPath.fork ?_ ?_ ?_",
                      "· simp [Proof.flag_zero, Nat.or_eq_zero_iff, passes, Guard.holds, "
                      "IR.Auto.ServiceReplay.arg, Storage.State.touch, FormalEVM.Exchange.factorySlot, EVM.modulus, "
                      "gt_iff_lt] <;> omega",
                      "· " + yes[0].replace("\n", "\n  "), "· " + no[0].replace("\n", "\n  ")]), gas + max(yes[1], no[1])


def generate(plan, code, labels, ops, entry_steps=None):
    from market import liquidity_guards

    # Storage loads require WarmPath.step/slot instead of the pure entry_steps.
    lp = plan["liquidity"]
    issue, burn = (lp[k] for k in ("issue", "burn"))
    x, y = (labels[row["name"] + ".body"] for row in (issue, burn))
    first, add, remove = (labels[name] for name in LOCKS)
    supply, minimum, registered = _blocks(code, x, first, ops)
    funded, = _blocks(code, labels["more"], add, ops)
    redeemed, enough = _blocks(code, y, remove, ops)
    checks = []
    seed = _tree("lpSeed", checks, minimum, _tree("lpRegistered", checks, registered))
    contribution, issue_gas = _tree("lpIssue", checks, supply, seed, _tree("lpFunded", checks, funded))
    withdrawal, burn_gas = _tree("lpBurn", checks, redeemed, _tree("lpEnough", checks, enough))
    deadline, common = liquidity_guards(lp)
    return f"""section
open IR.Auto.ServiceReplay IR.Auto.ServiceLiquidityEntry World.Execution
attribute [local irreducible] WarmPath
set_option linter.unusedSimpArgs false
def liquidityLayout : IR.Auto.ServiceLiquidityEntry.Layout :=
  ⟨{x}, {y}, {deadline}, {lp['minimum']}, {guards(common)}, {guards(issue['guards'])}, {guards(burn['guards'])},
   {issue_gas}, {burn_gas}⟩
{chr(10).join(checks)}

theorem lpAddition (d : Snapshot) (s : Storage.State) :
    WarmPath code d ⟨{x},[],[]⟩ s (addition liquidityLayout {first} {add} reject d s) {issue_gas} := by
  dsimp only [addition, liquidityLayout]
{indent(contribution, "  ")}

theorem lpRemoval (d : Snapshot) (s : Storage.State) :
    WarmPath code d ⟨{y},[],[]⟩ s (removal liquidityLayout {remove} reject d s) {burn_gas} := by
  dsimp only [removal, liquidityLayout]
{indent(withdrawal, "  ")}

theorem lpSource : IR.Auto.ServiceLiquidityEntry.linked raw DSL.Exchange.Full.imports liquidityLayout
    {json.dumps(issue["name"])} {json.dumps(burn["name"])} = true := by native_decide

theorem liquidityEntryPaths : IR.Auto.ServiceLiquidityEntry.Paths code gates readers {first} {add} {remove}
    reject {json.dumps(issue["name"])} {json.dumps(burn["name"])} liquidityLayout := by
  refine ⟨?_, ?_, lpAddition, lpRemoval, acquire ?_, acquire ?_, acquire ?_⟩
  all_goals native_decide

theorem liquidityEntry : {claim(plan, labels)} :=
  ⟨decoding, liquidityLayout, lpSource, liquidityEntryPaths⟩
end
"""
