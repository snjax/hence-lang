"""More expected calls never raise a claim, and no code is longer than a contract may be.

    python3 -B scripts/test_core_runs.py [SOURCE ...]

Without arguments: the coin Exchange, where a higher price for each byte once gave cheaper calls, and
smaller contracts. A lower limit then forces the shorter forms and at last a refusal.
"""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from unittest.mock import Mock, patch
import sys
import time

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
sys.path.insert(0, str(ROOT / "scripts"))
from backend.core import choose, codegen, ir, stock
from test_core_stock import export, unplaced

SOURCES = "examples/core/Pot.hence", "tests/core/spec/Vault.hence", "tests/core/Strings.hence", "examples/core/Exchange.hence"
SLOW = SOURCES[-1]      # one pass takes half a minute, so it is not compared with the search


def build(spec, runs):
    return codegen.Build(stock.lower(spec)[0], codegen.Options(packing=False, runs=runs, search=True), None, None)


def threaded(spec, reference):
    """A compiler running inside a worker must keep the same search space without forking."""
    def search():
        with patch.object(choose, "ProcessPoolExecutor", side_effect=AssertionError("fork in price search")), \
             patch.object(codegen, "ProcessPoolExecutor", side_effect=AssertionError("fork in stack search")):
            routine = Mock()
            codegen.forms(routine)
            assert [args[0][0] for args in routine.fit.call_args_list] == list(codegen.KEPT)
            return list(choose.ladder(build(spec, 10**6)))
    with ThreadPoolExecutor(1) as pool:
        actual = pool.submit(search).result()
    def images(rows):
        return [(n, out.creation, out.runtime, claims) for n, (out, claims) in rows]
    assert images(actual) == images(reference), "threaded search changed bytecode or gas claims"


def main():
    start = time.time()
    for f in sys.argv[1:] or SOURCES:
        spec = export(ROOT / f)
        rungs = list(choose.ladder(build(spec, 10**6)))
        if f != SLOW:
            threaded(spec, rungs)
        last = {}
        for runs, (out, claims) in rungs:
            for m, c in claims.items():
                assert last.get(m) is None or c is not None and c <= last[m], f"{f}: {m} claims {c} for {runs} calls, before {last[m]}"
            assert len(out.runtime) <= codegen.LIMIT
            assert not unplaced(out.hints), f"{f}: no place for {unplaced(out.hints)}"
            last = claims
        if f != SLOW:
            plain = codegen.compile(stock.lower(spec)[0], codegen.Options(packing=False))
            cost = lambda out: sum(m["gas"]["max"] or 0 for m in out.hints["methods"]) + choose.BYTE*len(out.runtime)/200
            assert cost(dict(rungs)[200][0]) <= cost(plain), f"{f}: the search for 200 calls is worse than one pass"
        print(f"{f}: {' '.join(str(len(out.runtime)) for _, (out, _) in rungs)} bytes, claims together "
              f"{' '.join(str(sum(c or 0 for c in claims.values())) for _, (_, claims) in rungs)}")
    # A limit between the shortest and the cheapest form, then one below all forms.
    spec, whole = export(ROOT / SOURCES[1]), codegen.LIMIT
    sizes = [len(out.runtime) for _, (out, _) in choose.ladder(build(spec, 10**6))]
    codegen.LIMIT = (sizes[0]+max(sizes))//2
    assert sizes[0] < len(codegen.compile(stock.lower(spec)[0], codegen.Options(packing=False, runs=10**6, search=True)).runtime) <= codegen.LIMIT
    codegen.LIMIT = sizes[0]//2
    try:
        codegen.compile(stock.lower(spec)[0], codegen.Options(packing=False))
        raise SystemExit("a runtime above the limit was accepted")
    except ir.IRError as e:
        print(f"refused: {e}")
    codegen.LIMIT = whole
    print(f"{time.time()-start:.0f} s")


if __name__ == "__main__":
    main()
