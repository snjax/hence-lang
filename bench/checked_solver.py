"""Verify solver packages, simulate updates and measure complete Cancun calls."""
import argparse
from pathlib import Path

from checked_expr import (D, H, MAX, chain, check_gas_schedule, checked, fit, isolated,
                          measure, next_d, next_y, prepare, toolchain, word)

RESULT = toolchain.ROOT / "bench/results/solvers.tsv"

# A closed arithmetic orbit exercises the explicit cap. The other examples
# cover one-step and multistep convergence, first and later arithmetic faults.
TOLERANCE = {"Exact": 0, "Band": 513}
CASES = {
    "Exact": (255, lambda v: v//2, [(0,), (1,), (4,), (MAX,), (1 << 253,)]),
    "Band": (4, lambda x, n: fit(n-x), [
        (0, 513), (513, 513), (514, 514), (0, 514), (0, MAX), (MAX, MAX),
        (MAX, 1), (514, 1024)]),
    "Cycle": (3, lambda x, n: fit(n-x), [
        (2, 10), (2, 5), (MAX, MAX), (MAX, 0), (0, 0)]),
    "Root": (64, lambda v, n: fit(v + n//v)//2, [
        (16, 256), (100, 81), (7, 100), (MAX, 0), (0, 1), (1, MAX), (MAX, MAX)]),
    "Invariant": (255, lambda d, *args: next_d(*args, d), [
        (410, 90, 300, 840, 246000, 599), (D, D, D, D, 900*D, 899),
        (D, D//1000, 2*D, D-D//1000, D*3, 2),
        (1, 0, 2, 3, 5, 7), (H, 1, 1, 1, 1, 1), (0, 1, 1, 1, 0, 0),
        (2, 1, 1, 1, MAX, 1), (2, 2, 2, 2, 3, MAX), (2, 10, 10, 10, 0, 1)]),
    "Reserve": (255, lambda y, *args: next_y(*args, y), [
        (300, 200, 100, 300), (D, D, D*D, D), (84, 55, 17, 84),
        (1, 0, 1, 4), (H, 1, 1, 1), (1, 1, 0, 3), (2, 1, MAX, 1),
        (2, MAX, 1, 2), (1, 0, 0, 0), (2, 1, MAX - 10, 4)]),
}


def result(name, arguments):
    limit, update, _ = CASES[name]
    v, *fixed = arguments
    for i in range(1, limit+1):
        try:
            w = update(v, *fixed)
        except ArithmeticError:
            return i, "fault", None
        if abs(w-v) <= TOLERANCE.get(name, 1):
            return i, "close", w
        v = w
    return limit, "cap", v


def requests(name, selector):
    _, _, vectors = CASES[name]
    data = [selector + b"".join(map(word, args)) for args in vectors]
    for raw, args in zip(data, vectors, strict=True):
        _, _, x = result(name, args)
        yield "fault" if x is None else "success", raw, 0, x
    raw = data[0]
    yield "success", raw + b"\xab\xcd\x00", 0, result(name, vectors[0])[2]
    for malformed, value in [(raw[:-1], 0), (b"", 0), (raw[:3], 0), (raw, 1),
                              (bytes([raw[0] ^ 1]) + raw[1:], 0)]:
        yield "abi", malformed, value, None


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    action = parser.add_mutually_exclusive_group(required=True)
    action.add_argument("--check", action="store_true")
    action.add_argument("--write", action="store_true")
    parser.add_argument("--packages", type=Path,
                        help="use already replayed base/NAME, opt/NAME packages, skipping certificate replay")
    args = parser.parse_args()
    if not __debug__:
        parser.error("assertions must be enabled")
    toolchain.activate()
    checked.build()
    rows = [["solver", "mode", "init_B", "runtime_B", "deploy_gas", "case", "steps",
             "exit", "output", "call_frame"]]
    with chain.anvil() as rpc:
        check_gas_schedule(rpc)
        for name in sorted(CASES):
            path = toolchain.ROOT / "examples/checked/solvers" / (name + ".hence")
            limit, _, vectors = CASES[name]
            for mode in ("base", "opt"):
                pkg = prepare(path, mode, args.packages, solver=True)
                assert checked.loads(pkg["meter.json"])["limit"] == limit
                with isolated(rpc):
                    deploy, calls, fees = measure(rpc, path, pkg, solver=True, requests_for=requests)
                for i, ((kind, _, _, expected), gas) in enumerate(zip(calls, fees, strict=True)):
                    if kind == "abi":
                        if i == len(vectors)+1:
                            rows.append([name, mode, *deploy, "abi_x5", 0, "revert", "-", gas])
                        continue
                    index = i if i < len(vectors) else 0
                    steps, exit_kind, out = result(name, vectors[index])
                    assert out == expected
                    case = i+1 if i < len(vectors) else "trailing"
                    rows.append([name, mode, *deploy, case, steps, exit_kind, "-" if out is None else out, gas])
                print(name, mode, *deploy, len(fees), "calls", flush=True)
    report = "".join("\t".join(map(str, row)) + "\n" for row in rows)
    if args.write:
        RESULT.write_text(report)
    elif RESULT.read_text() != report:
        raise SystemExit(f"measurement differs from {RESULT}")


if __name__ == "__main__":
    main()
