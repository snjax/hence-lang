"""Check generated layout migration obligations, optionally with both code images."""
import argparse
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from auto_spec import quote, seq
from auto_upgrade import Artifact, assemble, certify
import lake_build
from verify_fixed import ALLOWED, ROOT

SIZE = 1 << 160


def layout(fields, *slots, invariants=()):
    scalars = dict(slots)
    names = seq(quote(name) for name in fields)
    words = seq(quote(name) for name in scalars)
    locations = [f"({quote(name)}, .direct {slot})" for name, slot in slots]
    locations.extend(f"({quote(name)}, .bank {base})" for name, base in fields.items())
    declaration = f"""namespace FormalEVM.Generated
open DSL IR.Auto
def spec : Contract :=
  {{ name := "Probe", fields := {names}, scalars := {words},
    invariants := {seq(invariants)}, methods := [] }}
def layout : Layout := {seq(locations)}
end FormalEVM.Generated
"""
    return Artifact(b"", [], b"", b"", declaration, scalars)


def check(label, before, after, *, reject=False):
    # Keep the production generator's compatibility and durability proofs.
    # Deployment certificates run separately in test_auto_upgrade.py.
    code, marker, _ = assemble(before, after).partition("theorem verified : ReplacementFor")
    assert marker, "missing upgrade certificate"
    code += """
example (s : EVM.Storage.State) (ok : Ready Earlier.spec Earlier.layout s)
    (name : String) (declared : name ∈ Later.spec.fields) (owner : Nat) :
    state Later.layout s (.field name owner) =
      if name ∈ Earlier.spec.fields then state Earlier.layout s (.field name owner) else 0 :=
  (compatible.2 s ok).2.2 name declared owner
end FormalEVM.AutoUpgrade
#print axioms FormalEVM.AutoUpgrade.compatible
"""
    result = lake_build.run(ROOT, "env", "lean", "--trust=0", "--stdin", input=code,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    report = result.stdout.strip()
    if reject:
        # A syntax failure, timeout or exception is not a successful rejection.
        start = code[:code.index("theorem compatible")].count("\n") + 1
        stop = code[:code.index("theorem stableEarlier")].count("\n") + 1
        first = report.splitlines()[0]
        assert result.returncode == 1 and start <= int(first.split(":")[1]) < stop, (label, report)
        if reject == "sum":
            assert "omega could not prove" in first and report.count(": error:") == 1, (label, report)
        else:
            assert "Tactic `decide` proved" in first and "is false" in report, (label, report)
    else:
        assert result.returncode == 0, (label, report)
        prefix = "'FormalEVM.AutoUpgrade.compatible' depends on axioms: ["
        assert report.startswith(prefix) and report.endswith("]"), report
        assert set(report[len(prefix):-1].split(", ")) <= ALLOWED, report
    print(label, "rejected" if reject else "verified", flush=True)


def totals():
    bank = {"balance": SIZE}
    both = {**bank, "held": 2*SIZE}
    supply, locked = ("supply", 0), ("locked", 1)
    total = '.sum "balance" (.scalar "supply")'
    fresh = '.sum "held" (.scalar "locked")'
    cap = '.holds (.le (.scalar "supply") (.lit 100))'
    before = layout(bank, supply, invariants=(total, cap))
    after = layout(both, supply, locked, invariants=(fresh, cap, total))
    check("retained sum and a fresh zero sum", before, after)
    check("two retained sums", after, layout(both, supply, locked, ("extra", 2),
                                           invariants=(total, fresh, cap)))
    fixed = '.sum "balance" (.lit 100)'
    check("fixed sum", layout(bank, invariants=(fixed,)), layout(both, locked, invariants=(fixed,)))
    check("changed fixed sum", layout(bank, invariants=(fixed,)),
          layout(bank, invariants=('.sum "balance" (.lit 101)',)), reject="sum")
    check("new sum on an unconstrained bank", layout(bank, supply),
          layout(bank, supply, invariants=(total,)), reject="sum")
    check("fresh bank with a nonzero total", before,
          layout(both, supply, invariants=(total, '.sum "held" (.lit 1)')), reject="sum")


def linked_shares():
    from test_auto_address_upgrade import WORK, auto, compile_source
    raw = (ROOT / "examples/auto/Shares.fem").read_bytes()
    later = (raw.replace(b"contract Shares", b"contract MoreShares")
             .replace(b"{ balance: Nat }", b"{ reserved: Nat balance: Nat }")
             .replace(b"  state supply: Nat", b"  state supply: Nat\n  state held: Nat")
             .replace(b"  constructor()", b"  invariant sum(Wallet.reserved) = held\n  constructor()")
             .replace(b"  external mint", b"  external view locked(w: Wallet) = w.reserved\n  external mint"))
    assert later.count(b"invariant sum(") == 2
    WORK.mkdir(exist_ok=True)
    with TemporaryDirectory(dir=WORK) as tmp:
        base = Path(tmp)
        before = compile_source(base / "before", raw)
        after = compile_source(base / "after", later, auto.previous(base / "before"))
        assert auto.previous(base / "after").banks == ("balance", "reserved")
        assert after.slots == {**before.slots, "held": 1} and before.runtime != after.runtime
        certify(before, after, assemble(before, after, keep_behavior=True), keep_behavior=True)
        print("Shares upgrade verified", len(before.runtime), len(after.runtime), flush=True)


def main(linked=False):
    lake_build.build("FormalEVM.IR.Auto.Version", "FormalEVM.DSL.Conservation")
    empty = layout({})
    first = layout({"balance": SIZE})
    count, extra = ("count", 0), ("extra", 1)
    check("scalar", layout({}, count), layout({}, count, extra))
    check("first bank", empty, first)
    check("retained bank", first, first)
    check("extend two banks", layout({"balance": SIZE}, count),
          layout({"balance": SIZE, "debt": 2*SIZE, "credit": 3*SIZE}, count, extra))
    check("last valid bank", first, layout({"balance": SIZE, "debt": (1 << 256) - SIZE}))
    check("removed bank", first, empty, reject=True)
    check("moved bank", first, layout({"debt": SIZE, "balance": 2*SIZE}), reject=True)
    check("scalar in bank", first, layout({"balance": SIZE}, ("extra", SIZE)), reject=True)
    check("one word overflow", first, layout({"balance": SIZE, "debt": (1 << 256) - SIZE + 1}), reject=True)
    check("one word overlap", first, layout({"balance": SIZE, "debt": 2*SIZE-1}), reject=True)
    check("aliased banks", first, layout({"balance": SIZE, "debt": SIZE}), reject=True)
    totals()
    if linked:
        linked_shares()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--linked", action="store_true", help="replay the complete Shares upgrade certificate")
    main(parser.parse_args().linked)
