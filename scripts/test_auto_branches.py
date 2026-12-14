"""Exercise conditional operand reuse, residual guards, and independent replay."""
import argparse
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

from test_auto import ROOT, WORK, auto, checked_image, literal, parse, sample, trial
from auto_ast import paths
from auto_bounds import limits
from verify_auto import audit, obj
sys.path.insert(0, str(ROOT))
from backend.auto import conditions


MIXED = b"""contract Conditional {
  state held: Nat
  external draw(request: Nat, fee: Nat) {
    if request <= held { held -= request held -= fee }
  }
  external cap(x: Nat, y: Nat) {
    if x < 100 { if y <= x { held = x * y } }
  }
  external check(x: Nat) {
    if 0 < x { held = held / x }
  }
  external restricted(amount: Nat) {
    if amount <= held { require msg.sender != zero held = held - amount }
  }
}"""


def rules():
    contract = parse(MIXED)["ast"]["contract"]
    draw, cap, divide, restricted = [paths(m, lambda x: x) for m in contract["methods"]]
    x, y, held = ("arg", 0), ("arg", 1), ("scalar", "held")
    assert draw.off["path_conditions"] == (("lt", held, x),)
    assert draw.on["path_conditions"] == (("le", x, held),)
    # The first debit is covered. A distinct debit needs a residual check
    # against the remainder, after the static violation test.
    guards, implicit, _ = conditions(draw.on, ())
    assert not guards and implicit == [("le", y, ("sub", held, x))]
    assert conditions(divide.on, ())[:2] == ({}, [])
    guards, implicit, _ = conditions(restricted.on, ())
    assert len(guards) == 1 and not implicit
    env = limits(contract, cap.on.on)
    assert env[x] == env[y] == 99 and x not in limits(contract, cap.off)


CASES = {
    "Partial": [
        ("release", [40], 60), ("release", [61], 60), ("release", [60], 0), ("release", [0], 0)
    ],
    "Reservoir": [
        ("remaining", [], 800), ("draw", [301], 800), ("draw", [815], 800),
        ("draw", [120], 680), ("deduct", [220, False], 680), ("deduct", [220, True], 460),
        ("drain", [20], 440), ("drain", [500], 0),
    ],
}


def measure(name, raw, parsed, image, init):
    import auto_tune
    import auto_workload
    calls = [dict(name=f"m{i}", method=m, args=a) for i, (m, a, _) in enumerate(CASES[name])]
    workload = obj(dict(version=1, calls=calls))
    with auto_tune.sandbox() as (rpc, _, _):
        users = rpc.call("eth_accounts")[:10]
        profile = auto_workload.decode(workload, parsed, users, raw)
        observed, gas = auto_tune.measure(rpc, users, profile, init, image)
    for i, (method, args, amount) in enumerate(CASES[name]):
        trace = observed["calls"][f"m{i}"]
        assert list(trace["state"]["fields"].values()) == [amount]
        if method == "draw" and args == [301]:
            assert trace["result"] == "revert" and trace["output"] == f"0x27004540{301:064x}"
        else:
            assert trace["result"] == "success"
            assert trace["output"] == (f"0x{800:064x}" if method == "remaining" else "0x")
        if method == "draw" and args == [120]:
            log, = trace["logs"]
            assert log["data"] == f"0x{680:064x}" and log["topics"][1] == f"0x{120:064x}"
        else:
            assert not trace["logs"]
    print(name, gas, flush=True)


def ops(code, start):
    while start < len(code):
        op = code[start]
        yield start, op
        start += 1 + (op - 0x5f if 0x60 <= op <= 0x7f else 0)


def invert(image):
    # Valid layout and stack depth. Only the comparison's direction changes.
    pos, = [p for p, op in ops(image.runtime, image.starts[0]) if op == 0x11]
    image.runtime = image.runtime[:pos] + b"\x10" + image.runtime[pos+1:]


def main(linked, gas):
    WORK.mkdir(exist_ok=True)
    rules()
    with TemporaryDirectory(dir=WORK) as tmp:
        base = Path(tmp)
        for name in CASES:
            folder = base / name
            folder.mkdir()
            raw = sample("branches/" + name)
            parsed = parse(raw)
            auto.prepare(folder, raw, parsed, router="grouped" if name == "Reservoir" else None)
            image = checked_image(folder, parsed)
            code = [op for _, op in ops(image.runtime, min(image.starts))]
            if name == "Partial":
                assert code.count(0x54) == code.count(0x35) == code.count(0x57) == 1
                assert 0x61 not in code  # jump targets fit PUSH1
            else:
                assert image.mode == "grouped" and code.count(0x54) == 4
            print(name, len(image.runtime), "runtime bytes", flush=True)
            if gas:
                measure(name, raw, parsed, image, literal(folder, "creation.hex", 49152))
            if linked:
                audit(folder, raw, parsed, create=True)
        if linked:
            trial(base / "mixed", "Residual debit, product, division and sender", MIXED)
            trial(base / "bad", "Inverted branch", sample("branches/Partial"),
                  fault=invert, reject=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--linked", action="store_true", help="replay certificates and corruption control")
    parser.add_argument("--gas", action="store_true", help="measure the same transactions on local Anvil")
    opts = parser.parse_args()
    main(opts.linked, opts.gas)
