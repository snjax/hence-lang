"""Check verified static packages against CREATE and STATICCALL in a private Cancun Anvil."""
import argparse
import json
from pathlib import Path

from run import MAX, chain, check_gas_schedule, execute, hexfile, intrinsic, isolated, toolchain, word

FIRST = "0x5fbdb2315678afecb367f032d93f642f64180aa3"


def create(rpc, sender, rt, init=None, expected=None, *, gas=500_000):
    if init is None:
        # A real CREATE for each short test peer. The runtime is copied from byte 10.
        init = bytes([0x60, len(rt), 0x60, 10, 0x5f, 0x39, 0x60, len(rt), 0x5f, 0xf3]) + rt
    tx = {"from": sender, "data": "0x" + init.hex(), "gas": hex(expected or gas)}
    rc = execute(rpc, tx, (True, "0x" + rt.hex()))
    address = rc["contractAddress"].lower()
    assert rpc.call("eth_getCode", address, "latest") == "0x" + rt.hex()
    if expected is not None:
        assert int(rc["gasUsed"], 16) == expected, rc
    return address


def deploy(rpc, sender, folder, prefix=""):
    deploy_gas = json.loads((folder / f"{prefix}meter.json").read_text())["deployment"]
    runtime, init = (hexfile(folder / f"{prefix}{name}.hex") for name in ("runtime", "creation"))
    return create(rpc, sender, runtime, init, deploy_gas)


def peers(linked):
    if linked:
        yield "checked", None
        return
    # A complete first word reports the *child* input length, independent of any tail.
    for n in (0, 1, 31, 32, 33, 64):
        yield n, bytes.fromhex(f"365f5260{n:02x}5ff3")
    yield "revert", bytes.fromhex("365f5260205ffd")
    yield "static", bytes.fromhex("5f5fa000")  # LOG0 forbidden in a static child


def vectors(sig, n, label):
    head = sig + b"".join(word(i+1) for i in range(n))
    yield head, 0, True
    yield head + bytes(range(256)), 0, True
    if label == "checked":
        for w in (0, MAX):
            yield sig + word(w)*n, 0, True
    if label in ("checked", 32):
        for k in range(len(head)):
            yield head[:k], 0, False
        yield bytes([sig[0] ^ 1]) + head[1:], 0, False
        yield head, 1, False


def validate(rpc, client, label, n, tx, data, sent, warm, peer_cost, *, debit=0, denied=51):
    head = "0x" + data[:4 + 32*n].hex()
    accepted = sent and isinstance(label, int) and label >= 32
    expected = "0x" + word(4 + 32*n).hex() if accepted else "0x"
    if sent and label == "checked":
        # Compare against a direct execution of the verified peer image.
        accepted, response = rpc.query({"from": tx["from"], "to": FIRST, "data": head})
        if accepted:
            assert len(response) == 66
            expected = response
    assert rpc.query(tx) == (accepted, expected), (label, tx)
    receipt = rpc.send(tx)
    assert receipt["status"] == hex(int(accepted)) and not receipt["logs"], receipt
    trace = rpc.call("debug_traceTransaction", receipt["transactionHash"], {"tracer": "callTracer"})
    assert trace.get("output", "0x") == expected
    assert trace.get("error") == (None if accepted else "execution reverted")
    calls = trace.get("calls", [])
    assert len(calls) == int(sent)
    tx_cost = intrinsic(data) + 2400*int(warm)
    total = int(receipt["gasUsed"], 16)
    if sent:
        child, = calls
        assert child["type"] == "STATICCALL" and not child.get("calls")
        assert child["from"].lower() == client and child["to"].lower() == FIRST
        assert child["input"] == head and int(child.get("value", "0x0"), 16) == 0
        if isinstance(label, int):
            assert not child.get("error")
            reply = (word(4 + 32*n) + bytes(32))[:label]
            assert child.get("output", "0x") == "0x" + reply.hex()
        elif label in ("static", "revert"):
            assert child.get("error")
        # LibraryClient.setup + GAS + access. For up to 8 words the memory
        # expansion cost has no non-zero quadratic component.
        before = debit + 71 + 6*(n + 1) + (100 if warm else 2600)
        available = int(tx["gas"], 16) - tx_cost - before
        assert int(child["gas"], 16) == available - available//64
        spent = int(child["gasUsed"], 16)
        if isinstance(label, int):
            assert spent == 15 + 3*int(label > 32)
        elif label == "revert":
            assert spent == 15 and child["output"] == "0x" + word(4 + 32*n).hex()
        elif label == "static":
            assert spent == int(child["gas"], 16)
        elif accepted:
            assert spent == peer_cost
        expected_cost = before + spent + (30 if accepted else 29)
    else:
        expected_cost = denied
    assert total == tx_cost + expected_cost, (label, tx, trace, total, expected_cost)
    if accepted:
        # One unit below the observed execution cost cannot produce a result.
        low = rpc.send(dict(tx, gas=hex(total-1)))
        assert low["status"] == "0x0" and not low["logs"]
    return int(accepted)


def check(rpc, folder):
    meter = json.loads((folder / "meter.json").read_text())
    if meter["target"] != FIRST:
        raise ValueError(f"build {folder} with --at {FIRST} for Anvil's first CREATE")
    method, = json.loads((folder / "abi.json").read_text())
    n = meter["arity"]
    signature = f"{method['name']}({','.join(['uint256']*n)})"
    selector = bytes.fromhex(rpc.keccak(signature.encode())[2:10])
    assert meter["selector"] == int.from_bytes(selector, "big")
    sender = rpc.call("eth_accounts")[0]
    count = ok = calls = 0
    linked = meter["mode"] == "certified"
    peer_cost = json.loads((folder / "peer-meter.json").read_text())["successFrame"] if linked else None
    for label, rt in peers(linked):
        with isolated(rpc):
            addr = deploy(rpc, sender, folder, "peer-") if rt is None else create(rpc, sender, rt)
            assert addr == FIRST
            client = deploy(rpc, sender, folder)
            for warm in (False, True):
                for data, value, sent in vectors(selector, n, label):
                    tx = {"from": sender, "to": client, "gas": hex(500_000),
                          "data": "0x" + data.hex(), "value": hex(value)}
                    if warm:
                        tx["accessList"] = [dict(address=FIRST, storageKeys=[])]
                    ok += validate(rpc, client, label, n, tx, data, sent, warm, peer_cost)
                    count += 1
                    calls += int(sent)
    print(f"{signature} ({meter['mode']})  {count} cases, {calls} static calls, "
          f"{ok} successes and {ok} lower-budget controls", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("packages", nargs="+", type=Path, help="already verified package directories")
    args = parser.parse_args()
    if not __debug__:
        parser.error("assertions must be enabled")
    toolchain.activate()
    with chain.anvil() as rpc:
        check_gas_schedule(rpc)
        for folder in args.packages:
            check(rpc, folder)


if __name__ == "__main__":
    main()
