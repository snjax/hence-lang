"""Regressions for arithmetic tactic selection. Run with z3 and cvc5 installed."""
from argparse import ArgumentParser
from collections import Counter
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import auto
from test_generalization import Case, trial
import verify_auto


def bid(folder, *, product, limit):
    """The maximal product of two naturals with sum at most 93 is 46 * 47."""
    source = folder / "Bid.hence"
    op = "*" if product else "+"
    source.write_text(f"""contract Bid {{
  state capacity: Nat
  invariant capacity <= {limit}

  external book(units: Nat, rate: Nat) {{
    require units <= 93
    require rate <= 93
    require units + rate <= 93
    capacity = units {op} rate
  }}
}}
""")
    return source


def check(folder, solver, product, limit):
    source = bid(folder, product=product, limit=limit)
    package = auto.build(source, folder / f"{solver}-{limit}", trust=solver)
    verify_auto.verify(source, package, trust=solver)
    facts = json.loads((package / "trust.json").read_bytes())["additional"]
    providers = Counter(row["provider"] for row in facts)
    expected = 1 if product else 0
    if providers[solver] != expected or providers.keys() - {"native_decide", solver}:
        raise AssertionError(f"Expected {expected} {solver} assumptions, got {providers}")


def scaled(folder, solver):
    """Large right literals under a floor must prove and reject for the right reason."""
    # Distinct PUSH3 guards exercise closed immediate checks independently
    # of the wider PUSH8 coefficient.
    scale = 10**18
    sample = Case("scaled", f"""contract Scaled {{
  state due: Nat
  external quote(base: Nat, extra: Nat) {{
    require base <= 523907
    require extra <= 802791
    let amount = ((base + extra) * {scale}) / 28
    due = amount
    return amount
  }}
}}""", scale)
    record = trial(sample, 0, folder / f"{solver}-scaled", trust=solver)
    if (not record["passed"] or record["solver_facts"] != 0
            or record["refusal"] != "did not establish unsat (exit 0): sat"):
        raise AssertionError(record)


def reject(folder, solver):
    source = bid(folder, product=True, limit=46 * 47 - 1)
    package = folder / f"{solver}-invalid"
    try:
        auto.build(source, package, trust=solver)
    except SystemExit as exc:
        if f"{solver} did not establish unsat (exit 0): sat" not in str(exc) or package.exists():
            raise
    else:
        raise AssertionError("Certified a bound violated by book(46, 47)")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--solver", choices=("z3", "cvc5"))
    args = parser.parse_args()
    verify_auto.WORK.mkdir(exist_ok=True)
    with TemporaryDirectory(dir=verify_auto.WORK) as tmp:
        for solver in ([args.solver] if args.solver else ["z3", "cvc5"]):
            check(Path(tmp), solver, False, 93)
            check(Path(tmp), solver, True, 46 * 47)
            reject(Path(tmp), solver)
            scaled(Path(tmp), solver)
            print(f"{solver}: linear, nonlinear, scaled and invalid bounds checked", flush=True)
