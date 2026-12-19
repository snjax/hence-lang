"""Check prepared schedules against Python, the Lean gas function and Cancun."""
import argparse
from pathlib import Path

from checked_expr import (D, H, MAX, chain, check_gas_schedule, checked, fit, isolated,
                          measure, next_y, toolchain, word)
# checked_expr adds scripts/ to the import path.
import prepared as compiler

RESULT = toolchain.ROOT / "bench/results/prepared.tsv"
CASES = {
    "Reserve": [
        (90, 110, 100, 300), (D//3, D//3, 2000, D), (D//1000, D//2, 1000, D),
        (4, 90, 20, 72), (0, 2, 2, 3), (1, 0, 2, 3), (1, 2, 0, 3),
        (MAX, 2, 3, 7), (1, 2, 3, H), (1, 1, MAX, 1),
        (2, 1, 100, 0), (1, 1, 1, 0), (MAX//3, MAX//3, 1, H-1),
    ],
    "Root": [(9, 16), (1, 10**18), (1, 0), (0, 0), (0, 2), (MAX, 1), (H, H),
             (2, 32), (1, MAX-1), (2, 10**38), (1, 3)],
}


def reference(name, args):
    """Independent integer model with exact checks on intermediate operations."""
    try:
        if name == "Reserve":
            x, z, amp, d = args
            ann = fit(3*amp)
            c = fit(d*d) // fit(3*x)
            c = fit(c*d) // fit(3*z)
            c = fit(c*d) // fit(3*ann)
            b = fit(fit(x+z) + d//ann)
            limit, v = 255, d
            def step(y):
                return next_y(b, c, d, y)
        else:
            x, y = args
            limit, v, product = 64, fit(x+y)//2, fit(x*y)
            def step(t):
                return fit(t + product//t)//2
    except ArithmeticError:
        return 0, "setup", None
    for i in range(1, limit+1):
        try:
            w = step(v)
        except ArithmeticError:
            return i, "update", None
        if abs(w-v) <= 1:
            return i, "close", w
        v = w
    return limit, "cap", v


def requests(name, selector):
    for args in CASES[name]:
        raw = selector + b"".join(map(word, args))
        _, _, x = reference(name, args)
        yield "fault" if x is None else "success", raw, 0, x
    args = CASES[name][0]
    raw = selector + b"".join(map(word, args))
    yield "success", raw + b"\xab\xcd\x00", 0, reference(name, args)[2]
    for data, value in [(raw[:-1], 0), (b"", 0), (raw[:3], 0), (raw, 1),
                        (bytes([raw[0] ^ 1]) + raw[1:], 0)]:
        yield "abi", data, value, None


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    action = parser.add_mutually_exclusive_group(required=True)
    action.add_argument("--check", action="store_true")
    action.add_argument("--write", action="store_true")
    parser.add_argument("--save", type=Path, help="save verified packages for separate replay")
    args = parser.parse_args()
    if not __debug__:
        parser.error("assertions must be enabled")
    toolchain.activate()
    compiler.build()
    rows = [["name","objective","init_B","runtime_B","deploy_gas","case","updates","exit","output","frame"]]
    for name, vectors in sorted(CASES.items()):
        path = toolchain.ROOT / "examples/checked/prepared" / (name + ".hence")
        source = path.read_bytes()
        details = compiler.describe(source)
        cache = {}
        for mode in ("base", "gas", "size"):
            options = dict(optimize=False) if mode == "base" else dict(objective=mode)
            proposed = compiler.propose(details, **options)
            fingerprint = tuple(sorted(proposed.items()))
            if fingerprint not in cache:
                cache[fingerprint] = compiler.check(source, proposed)
            pkg = cache[fingerprint]
            if args.save:
                folder = args.save / mode / name
                folder.mkdir(exist_ok=True, parents=True)
                for title, value in pkg.items():
                    (folder/title).write_text(value)
            with chain.anvil() as rpc:
                check_gas_schedule(rpc)
                with isolated(rpc):
                    deploy, calls, fees = measure(rpc, path, pkg, prepared=True, requests_for=requests)
            for i, ((kind, _, _, expected), gas) in enumerate(zip(calls, fees, strict=True)):
                if kind == "abi":
                    if i == len(vectors)+1:
                        rows.append([name, mode, *deploy, "abi_x5", 0, "revert", "-", gas])
                    continue
                index = i if i < len(vectors) else 0
                steps, exit_kind, out = reference(name, vectors[index])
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
