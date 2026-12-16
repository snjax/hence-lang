"""Check generated layout migration obligations in Lean, independent of deployment proofs."""
import subprocess

from auto_spec import quote, seq
from auto_upgrade import Artifact, assemble
import lake_build
from verify_fixed import ALLOWED, ROOT

SIZE = 1 << 160


def layout(fields, *slots):
    scalars = dict(slots)
    names = seq(quote(name) for name in fields)
    words = seq(quote(name) for name in scalars)
    locations = [f"({quote(name)}, .direct {slot})" for name, slot in slots]
    locations.extend(f"({quote(name)}, .bank {base})" for name, base in fields.items())
    declaration = f"""namespace FormalEVM.Generated
open DSL IR.Auto
def spec : Contract := {{ name := "Probe", fields := {names}, scalars := {words}, methods := [] }}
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
        assert result.returncode == 1 and "Tactic `decide` proved" in first, (label, report)
        assert start <= int(first.split(":")[1]) < stop and "is false" in report, (label, report)
    else:
        assert result.returncode == 0, (label, report)
        prefix = "'FormalEVM.AutoUpgrade.compatible' depends on axioms: ["
        assert report.startswith(prefix) and report.endswith("]"), report
        assert set(report[len(prefix):-1].split(", ")) <= ALLOWED, report
    print(label, "rejected" if reject else "verified", flush=True)


def main():
    lake_build.build("FormalEVM.IR.Auto.Version")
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


if __name__ == "__main__":
    main()
