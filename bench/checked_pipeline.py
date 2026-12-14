"""Differential checks for checked pipeline runtime, output, setup and gas."""
import argparse
from itertools import permutations
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from checked_expr import (MAX, chain, check_gas_schedule, checked, fit, isolated,
                          measure, next_d, next_y, toolchain, word)
# checked_expr adds scripts/ to the import path.
import pipeline

RESULT = toolchain.ROOT / "bench/results/pipeline.tsv"
WAD = 10**18
RATES = (WAD, 10**30, 10**30)
UNIT = (WAD, 10**6, 10**6)


def solve(seed, limit, fn, counts):
    counts.append(0)
    for i in range(1, limit+1):
        counts[-1] = i
        z = fn(seed)
        if abs(z-seed) <= 1:
            return z
        seed = z
    return seed


def distance(x, y, counts):
    product, seed = fit(x*y), fit(x+y)//2
    mean = solve(seed, 64, lambda v: fit(v+product//v)//2, counts)
    center = solve(fit(seed-mean), 64, lambda v: fit(v+mean//v)//2, counts)
    return fit(fit(center*2)+mean)


def quote(x, y, z, amp, fee, i, j, dx, counts):
    if i >= 3 or j >= 3 or i == j:
        raise ArithmeticError
    xp = [fit(raw * rate)//WAD for raw, rate in zip((x,y,z), RATES)]
    ann, total = fit(amp*3), fit(sum(xp))
    fixed = [fit(r * 3) for r in xp] + [fit(ann*total), fit(ann-1)]
    d = solve(total, 255, lambda v: next_d(*fixed, v), counts)
    xp[i] = fit(xp[i]+fit(dx*RATES[i])//WAD)
    out = xp.pop(j)
    c = d
    for r in (*xp, ann):
        c = fit(c*d)//fit(3*r)
    b = fit(sum(xp) + d//ann)
    v = solve(d, 255, lambda y: next_y(b,c,d,y), counts)
    coins = fit(fit(out-v-1)*WAD)//RATES[j]
    return fit(coins - fit(coins*fee)//10**10)


def quotes():
    for base, amp in [((10**24, 10**12, 10**12), 2000),
                      ((10**20, 447321289, 31000000), 230)]:
        for i, j in permutations(range(3), 2):
            yield *base, amp, 4_000_000, i, j, UNIT[i]
    base = (10**18, 10**6, 10**6)
    for i, j in [(0,0), (1,1), (2,2), (0,3), (3,1), (MAX,1), (1,MAX)]:
        yield *base, 500, 0, i, j, 1
    for dx in [0, 1, 10**6, 10**24, MAX]:
        yield *base, 500, 1_000_000, 0, 1, dx
    for amp, fee in [(0,0), (MAX,1), (5,10**10), (99,MAX), (1,0)]:
        yield *base, amp, fee, 2, 0, UNIT[2]
    for balances in [(0,0,0), (1,0,1), (MAX,1,1), (MAX//WAD,10**6,10**6),
                     (15*10**18, 4*10**7, 1)]:
        yield *balances, 199, 40000, 1, 2, 10**6


CASES = {
    "Distance": (distance, [(12, 108), (2, 32), (0, 99), (1, 10**18), (0, 0),
                            (10, 10), (MAX, 1), (MAX, 0), (MAX, MAX)]),
    "Quote": (quote, list(quotes())),
}


def reference(name, i):
    f, vectors = CASES[name]
    counts = []
    try:
        return counts, f(*vectors[i], counts)
    except ArithmeticError:
        return counts, None


def requests(name, selector):
    vectors = CASES[name][1]
    for i, args in enumerate(vectors):
        raw = selector + b"".join(map(word, args))
        _, x = reference(name, i)
        yield "fault" if x is None else "success", raw, 0, x
    raw = selector + b"".join(map(word, vectors[0]))
    yield "success", raw + b"\xab\xcd\x00", 0, reference(name, 0)[1]
    for data, value in [(raw[:-1], 0), (b"", 0), (raw[:3], 0), (raw, 1),
                        (bytes([raw[0] ^ 1]) + raw[1:], 0)]:
        yield "abi", data, value, None


def crosscheck(source):
    """Independent historical DSL model. This is a differential test,
    separate from the universal certificate against the parsed pipeline."""
    vectors = CASES["Quote"][1]
    script = f"""import FormalEVM.DSL.ThreePool.Math
import FormalEVM.DSL.Source.Pipeline
open FormalEVM.DSL
def cases : List (List Nat) := {list(map(list,vectors))}
#eval show IO Unit from do
  let .ok s := Source.Pipeline.parse {list(source)} | throw (IO.userError "parse")
  for args in cases do
    let [x,y,z,a,f,i,j,dx] := args | throw (IO.userError "arity")
    let historical := ThreePool.Math.getDy ⟨x,y,z⟩ a f i j dx
    unless historical == s.eval args do throw (IO.userError (toString args))
"""
    with TemporaryDirectory(dir=checked.WORK) as folder:
        path = Path(folder) / "Compare.lean"
        path.write_text(script)
        subprocess.run(["lean", path], cwd=checked.ROOT, env=checked.verify.environment(folder), check=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    action = parser.add_mutually_exclusive_group(required=True)
    action.add_argument("--check", action="store_true")
    action.add_argument("--write", action="store_true")
    parser.add_argument("--save", type=Path, help="save verified deliveries for separate replay")
    parser.add_argument("--packages", type=Path, help="reuse already verified deliveries without Lean replay")
    args = parser.parse_args()
    if not __debug__:
        parser.error("assertions must be enabled")
    toolchain.activate()
    pipeline.build()
    subprocess.run(["lake","build","FormalEVM.DSL.ThreePool.Math"], cwd=checked.ROOT, check=True)
    rows = [["name","init_B","runtime_B","deploy_gas","case","updates_1","updates_2","status","output","frame"]]
    for name, (_, vectors) in CASES.items():
        path = checked.ROOT / "examples/checked/pipeline" / (name+".fem")
        source = path.read_bytes()
        if name == "Quote":
            crosscheck(source)
        proposed = pipeline.propose(pipeline.describe(source))
        if args.packages:
            saved = {k:(args.packages/name/k).read_bytes().decode() for k in checked.FILES}
            assert all(v == saved[k] for k, v in proposed.items())
            assert saved["Certificate.lean"] == checked.documents(source,saved,pipeline=True)[0]
            pkg = saved
        else:
            pkg = pipeline.check(source, proposed)
        if args.save:
            folder = args.save/name
            folder.mkdir(exist_ok=True, parents=True)
            for title, value in pkg.items():
                (folder/title).write_text(value)
        with chain.anvil() as rpc:
            check_gas_schedule(rpc)
            with isolated(rpc):
                deploy, calls, fees = measure(rpc, path, pkg, pipeline=True, requests_for=requests)
        for index, ((kind, _, _, expected), gas) in enumerate(zip(calls, fees, strict=True)):
            if kind == "abi":
                if index == len(vectors)+1:
                    rows.append([name, *deploy, "abi_x5", "-", "-", "revert", "-", gas])
                continue
            counts, out = reference(name, index if index < len(vectors) else 0)
            assert out == expected
            case = index+1 if index < len(vectors) else "trailing"
            rows.append([name, *deploy, case, *(counts + [0,0])[:2],
                         "revert" if out is None else "ok", "-" if out is None else out, gas])
        print(name, *deploy, len(fees), "calls", flush=True)
    report = "".join("\t".join(map(str, row)) + "\n" for row in rows)
    if args.write:
        RESULT.write_text(report)
    elif RESULT.read_text() != report:
        raise SystemExit(f"measurement differs from {RESULT}")


if __name__ == "__main__":
    main()
