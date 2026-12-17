"""Infer a single scalar delta and replay it on deployed Fixed bytecode."""
from pathlib import Path
from tempfile import TemporaryDirectory

from test_fixed_replies import ROOT, chain, compiler, exercise, priced


def examples():
    budget = (ROOT / "examples/fixed/Budget.lean").read_text()
    inferred = (budget.replace("reserved += n", "reserved = ?")
                .replace("reserved -= n", "reserved = ?", 1)
                .replace("paid += n", "paid = ?"))
    yield "Budget", budget, inferred, {
        "available()", "reserved()", "paid()", "reserve(uint256)", "cancel(uint256)", "settle(uint256)"}

    # The unknown and the delta can be on opposite sides, in either order.
    supply = """import FormalEVM.DSL.Fixed.Contract
open FormalEVM DSL.Fixed DSL.Fixed.Concise

contract Capital (a, _msg) {
  state free, locked, issued, anchor : Nat
  invariant a.anchor = 0 ∧ ((a.issued + 4) = (a.free + a.locked) + 4)
  internal issue(n) =>
    update a { issued += n, free += n }
  view supply() : uint256 => a.issued
  external create(n : uint256) => issue(n)
  external redeem(n : uint256) =>
    update a { free -= n, issued -= n }
  external freeze(n : uint256) =>
    update a { locked += n, free -= n }
}
"""
    yield "Capital", supply, (supply.replace("issued += n", "issued = ?")
                              .replace("free -= n, issued", "free = ?, issued")
                              .replace("locked += n", "locked = ?")), {
                                  "supply()", "create(uint256)", "redeem(uint256)", "freeze(uint256)"}


def refusals():
    missing = "expected one matching invariant"
    pair = "free -= n, held = ?"
    cases = [
        ("s.free - s.held = 0", pair, missing),
        ("s.free + 2 * s.held = s.total", pair, missing),
        ("s.free + s.held = s.total ∨ s.free = 0", pair, missing),
        ("s.held + s.held = s.free", pair, "expected one occurrence"),
        ("s.free + s.held = s.total ∧ s.held = 0", pair, "multiple matching"),
        ("s.free + s.held = s.total", pair + ", total += n", "expected exactly one other"),
        ("s.free + s.held = s.total", "free = ?, held = ?", "expected an explicit scalar"),
        ("s.free + s.held = s.total", "free = n, held = ?", "expected an explicit scalar"),
        ("s.free + s.held = s.total", "free = ?", "expected exactly one other"),
        ("s.free + s.held = s.total ∧ sumsTo s.book s.held", pair, "ambiguous scalar"),
    ]
    source = "import FormalEVM.DSL.Fixed.Balances\nopen FormalEVM DSL.Fixed DSL.Fixed.Concise\n"
    for i, (law, writes, _) in enumerate(cases):
        source += f"""
contract Negative{i} (s, _msg) {{
  state free, held, total : Nat
  state book : Nat[address]
  invariant {law}
  external move(n : uint256) =>
    update s {{ {writes} }}
}}
"""
    try:
        compiler.fixed._lake("env", "lean", "--trust=0", "--stdin", source=source)
    except RuntimeError as exc:
        errors = [ln.split("error: ", 1)[1] for ln in str(exc).splitlines() if "error: " in ln]
        expected = [label for *_, label in cases]
        assert len(errors) == len(cases) and all(e.startswith(x) for e, x in zip(errors, expected)), exc
    else:
        raise AssertionError("accepted unsupported or ambiguous scalar conservation")


def reject_redirected_write(src, package):
    # Change the destination in the compiler's proposal and regenerate all
    # paths. The consistency check must fail at the third method's post-state.
    source = compiler.prelude(src)
    plan = compiler.propose(source, src.stem)
    writes = plan[2].rows["freeze"]["writes"]
    locked, = (w for w in writes if w[0] == 1)
    locked[0] = 3
    wrong = compiler.generate_package("build", src, None, "native", src.read_text(),
                                      proposal=compiler.Proposal(src.stem, source, plan))
    assert wrong["runtime.hex"] != (package / "runtime.hex").read_text()
    assert wrong["abi.json"] == (package / "abi.json").read_text()
    try:
        compiler.replay(wrong, "native")
    except SystemExit as exc:
        if ('replay failed for method "freeze" (row 3)' not in str(exc)
                or "first goal" not in str(exc) or "True.intro" in str(exc)):
            raise
    else:
        raise AssertionError("redirected SSTORE passed semantic replay")


def check(tmp):
    compiler.build_modules("DSL.Fixed.Balances")
    refusals()
    for name, plain, inferred, methods in examples():
        src, package = tmp / (name + ".lean"), tmp / name
        assert inferred.count("= ?") == 3
        src.write_text(inferred)
        gas = priced("build", src, package, methods, "native")
        assert priced("verify", src, package, methods, "native") == gas
        if name == "Capital":
            reject_redirected_write(src, package)
        src.write_text(plain)
        explicit = compiler.generate_package("build", src, None, "native", plain)
        for key in ("abi.json", "runtime.hex", "creation.hex"):
            assert (package / key).read_text() == explicit[key], (name, key)
        if name == "Budget":
            with chain.anvil() as rpc:
                exercise(rpc, package)
        print(name, len(gas["methods"]), "methods verified, byte-identical", flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("assertions must be enabled")
    with TemporaryDirectory() as directory:
        check(Path(directory))
