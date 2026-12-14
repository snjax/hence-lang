"""Specialize the Flash theorem at both word boundaries and check every package component."""
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json

import allowance as a
import verify


def negative(proof):
    try:
        a.replay(proof)
    except ValueError as exc:
        if "error:" in str(exc) and "decide" in str(exc):
            return
        raise
    raise SystemExit("Lean accepted an incorrect Flash statement")


def edge(case):
    params, price, flags, state = case
    files = a.checked(*params)
    data = json.loads(files["scenario.json"])
    rows = data["receipts"]
    if (data["gas"] != price or [row["success"] for row in rows] != flags or
            [rows[-1][k] for k in ("pool", "borrower", "allowance", "fees")] != state):
        raise SystemExit("Wrong Flash boundary receipt")


def suite():
    tests = [((0, 3, 1, [1, 0, a.MAX]), 87287, [False] * 3, [3, 1, 0, 0]),
             ((a.MAX, 1000, 4, [0, 1000, 1002, 1, a.MAX]), 107571,
              [False, True, True, False, False], [1004, 0, a.MAX, 4])]
    for invalid in [(True, 0, 0, []), (a.MAX + 1, 0, 0, []), (1, a.SUPPLY, 1, []),
                    (1, 0, 0, [-1]), (1, 0, 0, [a.MAX + 1]), (0, 0, 1, [False])]:
        try:
            a.package(*invalid)
        except ValueError:
            continue
        raise SystemExit("Accepted invalid allowance input")
    args = a.inputs(verify.ROOT / "examples/flash/allowance.json")
    files = a.checked(*args)
    data = json.loads(files["scenario.json"])
    init, runtime = (bytes.fromhex(files[key + ".hex"]) for key in ("creation", "runtime"))
    gas, rows = data["gas"], data["receipts"]
    prefix = bytes([init[0] ^ 1]) + init[1:]
    suffix = init[:-1] + bytes([init[-1] ^ 1])
    status = [dict(rows[0], success=not rows[0]["success"]), *rows[1:]]
    balance = [*rows[:-1], dict(rows[-1], fees=rows[-1]["fees"] + 1)]
    altered = [(prefix, runtime, gas, rows), (suffix, runtime, gas, rows),
               (init, runtime[:-1], gas, rows), (init, runtime, gas - 1, rows),
               (init, runtime, gas, status), (init, runtime, gas, balance)]
    with ThreadPoolExecutor(max_workers=2) as pool:
        list(pool.map(edge, tests))
        list(pool.map(negative, [a.certificate(*args, *changes) for changes in altered]))
    folder = verify.WORK / "FlashAllowance"
    folder.mkdir(exist_ok=True)
    for key, text in files.items():
        (folder / key).write_text(text)
    print("Verified zero and unlimited approvals, rejected six altered Flash statements")
    digest = {k: hashlib.sha256(v.encode()).hexdigest() for k, v in files.items()}
    print("Replayed FlashAllowance. SHA256 " + json.dumps(digest, sort_keys=True))


if __name__ == "__main__":
    suite()
