"""Run the optimizer studies in Anvil from the repository root."""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import core_gas as gas
import run

BUILD = "tree:.,packing=true"


def study(name, option):
    source = f"bench/studies/{name}.hence"
    runs, _ = gas.measure(source, {"off": f"{BUILD},{option}=false", "on": BUILD}, jobs=2, writes=True)
    off, on = runs.values()
    assert not off["notes"] and not on["notes"] and on["calls"]
    assert gas.told(off) == gas.told(on), gas.differences(off, on)
    print(f"{name:8} {off['birth']['size']} -> {on['birth']['size']} bytes, "
          f"{gas.total(off) - gas.total(on):,} gas saved on {len(on['calls'])} calls")
    pairs = list(zip(off["calls"], on["calls"]))
    if name == "Quote":
        assert off == on
    elif name == "Credit":
        zero = [(a, b) for a, b in pairs if b["ok"] and int(b["logs"][0][2], 16) == 0]
        assert zero and all(a["slots"] and not b["slots"] and len(b["logs"]) == 1 and b["gas"] < a["gas"]
                            for a, b in zero)
    else:
        accepted = [(a, b) for a, b in pairs if b["tag"].endswith(" accepted") and b["ok"]]
        assert accepted
        for a, b in accepted:
            assert a["parts"]["sload"] == 2200 and b["parts"]["sload"] == 2100
            assert [s["cold"] for s in a["accesses"] if s["op"] == "SLOAD"] == [True, False]
            assert [s["cold"] for s in b["accesses"] if s["op"] == "SLOAD"] == [True]
            assert b["gas"] < a["gas"]
        if name == "Gated":
            refused = [b for _, b in pairs if b["tag"].endswith(" quote, refused") and not b["ok"]]
            assert refused and all(not b["slots"] for b in refused)


def replay(name, cases):
    init, _ = gas.image(BUILD, f"bench/studies/{name}.hence")
    with run.chain.anvil("--steps-tracing", "--timestamp", str(gas.START)) as rpc:
        sender = rpc.call("eth_accounts")[0]
        selectors = {sig: rpc.keccak(sig)[:10] for sig in dict.fromkeys(sig for sig, _, _ in cases)}
        steps = [(data, {"from": sender, "data": selectors[sig] + data}) for sig, data, _ in cases]
        result = gas.replayed(rpc, init, b"", steps, True)
    assert len(result["calls"]) == len(cases)
    wide = False
    for c, (sig, data, expected) in zip(result["calls"], cases):
        answer = "0x" if expected in (None, "") else f"0x{expected:064x}"
        assert c["ok"] == (expected is not None) and c["output"] == answer, (sig, data, c)
        if name == "Times" and sig in (b"set(uint256,uint256)", b"stop()"):
            incoming = bool(data) and int(data[-64:], 16) >= 2**65-1
            writes = 1 + int(wide or incoming)
            assert len(c["slots"]) == writes and all(pair[1] == 1 for pair in c["slots"].values()), c["slots"]
            wide = incoming
        if name == "Times" and sig == b"deadline()":
            assert len(c["slots"]) == (1 if expected < 2**65-1 else 2)
        if name == "Select" and sig == b"quote(uint256)" and expected is not None:
            assert len(c["slots"]) == 3 and c["parts"]["sload"] <= 6400
    print(f"{name:8} {result['birth']['size']} bytes, {len(cases)} ABI cases")


def coins():
    """Each index is an ABI int128 word. Check the raw bytes against the enum domain."""
    values = (0, 1, 2, 3, 2**127-1, 2**127, 2**128-1, 2**128+1, 2**256-2**127, 2**256-1)
    cases = []
    for i in values:
        for j in values:
            data = f"{i:064x}{j:064x}"
            answer = int(i != j) if i < 3 and j < 3 else None
            cases.extend(((data, answer), (data + "deadbeef", answer)))
    cases.extend((("00"*63, None), ("", None)))
    replay("Coins", [(b"distinct(int128,int128)", data, answer) for data, answer in cases])


def scale():
    """Use the original unbounded product as an oracle, including products that wrap to zero in EVM."""
    cases = []
    for small, unit in enumerate((1, 10**12)):
        limit = 10**30 // unit
        for amount in (0, 1, limit-1, limit, limit+1, 2**244, 2**256-1):
            cases.append((f"{amount:064x}{small:064x}", int(amount * unit <= 10**30)))
    replay("Scale", [(b"fits(uint256,bool)", data, answer) for data, answer in cases])


def select():
    """Check selection before and after initializing all three slots."""
    quote = b"quote(uint256)"
    cases = [(quote, "00"*32, None)]
    cases.extend((b"set(uint256,uint256)", f"{k:064x}{k+1:064x}", "") for k in range(3))
    cases.extend((quote, f"{k:064x}", k+1 if k < 3 else None) for k in range(4))
    replay("Select", cases)


def quot():
    """Both the product and the rounding increment can carry into the high word."""
    last = 2**256 - 1
    cases = []
    for a in (0, 1, 2**128, 2**255, last - 1, last):
        for d in (0, 1, 2, 3, last // 2, last - 1, last):
            for b in (0, 1, d // 2, max(0, d-1), d, last):
                answer = (a*b + d - 1) // d if d and b <= d else None
                cases.append((b"round(uint256,uint256,uint256)", f"{a:064x}{b:064x}{d:064x}", answer))
    replay("Quot", cases)


def times():
    """The deadline and the value before it fit even when their ABI encoding fills a word."""
    escape = 2**65-1
    cases = []
    for t in (0, 2**64, escape-1, escape, escape+1, 2**256-1, 2):
        future = t > gas.START + 100
        cases.extend([(b"set(uint256,uint256)", f"{17:064x}{t:064x}", ""),
                      (b"deadline()", "", t), (b"quote()", "", 17 if future else 0),
                      (b"limit()", "", 18 if future else 17)])
    cases.extend([(b"set(uint256,uint256)", f"{4:064x}{escape:064x}", ""),
                  (b"stop()", "", ""), (b"quote()", "", 0), (b"limit()", "", 4)])
    replay("Times", cases)


if __name__ == "__main__":
    run.toolchain.activate()
    for contract in ("Quote", "Steps", "Gated"):
        study(contract, "forward")
    study("Credit", "identity")
    coins()
    scale()
    select()
    times()
    quot()
