"""Check mixed CALL sharing, per-method pricing and independent Lean replay."""
import os
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import patch

import fixed_views as compiler
from backend import fixed_dispatch, fixed_sends, fixed_update_image, fixed_updates, lift_remote
from fixed_fixture import fixed_builds


def images(*, first_write=False, change_tag=False):
    # Opposite target orders share one physical body. The second CALL uses
    # the word returned by the read, including across the first CALL.
    rows = []
    for i, name in enumerate(("east", "west")):
        read = dict(target=i, tag=0xe1e2e3e4, args=[])
        take = dict(target=1-i, tag=0xabc12345, args=["sender", "self" if first_write else "temp0"])
        last = dict(target=i, tag=take["tag"] + int(change_tag), args=["sender", "temp0"])
        a, b = (take, read) if first_write else (read, take)
        rows.append(dict(a, name=name, types=[], writes=[], reads=[int(first_write)], following=[b, last]))
    methods = {r["name"]: (0xb3d55660+i, 0, False) for i, r in enumerate(rows)}
    windows, costs = fixed_sends.call_windows([fixed_sends.Send.parse(row) for row in rows])
    assert windows == {2: None if first_write or change_tag else take["tag"]}
    assert costs == {"east": -43, "west": -43}

    def build(**kw):
        return fixed_update_image.compile_runtime(fixed_updates.Updates([]), methods=methods, sends=rows, **kw)

    shared, direct = build(expected_calls=0), build(expected_calls=10_000)
    assert shared.code.count(b"\x5a\xf1") == 1 and direct.code.count(b"\x5a\xf1") == 2
    assert shared.code.count(bytes.fromhex("abc12345")) == (2 if first_write and not change_tag else 1)
    assert len(shared.code) < len(direct.code)
    for image in (shared, direct):
        assert build(match_code=image.code) == image
        for pc in image.body_pc:
            trace = lift_remote.trace(image.code, pc, effects=True, mixed=True)
            assert trace.count(".move .direct ") == 2 and trace.count("(.direct ") == 1
    delta = fixed_dispatch.deployment(direct.code, None) - fixed_dispatch.deployment(shared.code, None)
    crossover = (delta + 42)//43
    assert build(expected_calls=crossover-1) == shared
    assert build(expected_calls=crossover) == direct
    assert build(call_weights={"east": crossover}) == direct
    assert build(call_weights={"0xffffffff": 10_000}) == shared
    return shared, direct


def compare_gas(rpc, pair):
    from allowance_fixture import create, word
    from backend.constructor import creation
    from fixed_token_fixture import TRUE, check_call
    owner = rpc.call("eth_accounts")[0]
    peers = [create(rpc, owner, bytes.fromhex("60015f5260205ff3")) for _ in range(2)]
    slots = [(i, "addr", int(a, 16)) for i, a in enumerate(peers)]
    clients = [create(rpc, owner, out.code, creation(out.code, [], slots)) for out in pair]
    for i in range(2):
        gas = []
        for client in clients:
            tx = {"from": owner, "to": client, "gas": hex(200_000), "data": f"0x{0xb3d55660+i:08x}"}
            receipt = rpc.send(tx)
            assert receipt["status"] == "0x1"
            gas.append(int(receipt["gasUsed"], 16))
            trace = rpc.call("debug_traceTransaction", receipt["transactionHash"], {"tracer": "callTracer"})
            read, first, last = trace["calls"]
            assert not check_call(read, "STATICCALL", client, peers[i], "0xe1e2e3e4", TRUE)
            payload = "0xabc12345"+word(owner)+word(1)
            for frame, peer in ((first, peers[1-i]), (last, peers[i])):
                assert not check_call(frame, "CALL", client, peer, payload, TRUE)
        assert gas[0] - gas[1] == 43


def replay(tmp):
    source = tmp / "MeasuredPair.lean"
    source.write_text("""import FormalEVM.DSL.Fixed.Contract
import FormalEVM.DSL.Fixed.Peer
open FormalEVM DSL.Fixed DSL.Fixed.Concise DSL.Fixed.Peer

interface Asset {
  view balanceOf(address) : uint256
  external pay(address, uint256) : bool
}

contract MeasuredPair (s, msg) {
  state left, right : address
  constructor(first : address, second : address) => return { left := first, right := second }
  external settle(n : uint256) => do
    let amount ← readFrom s.left Asset.balanceOf(msg.self)
    requireTrue s.left Asset.pay(msg.sender, amount)
    requireTrue s.right Asset.pay(msg.sender, n)
    unchanged s
}
""")
    files = compiler.run("build", source, tmp / "pair", "native")
    assert bytes.fromhex(files["runtime.hex"]).count(b"\x5a\xf1") == 1
    plan = fixed_sends.call_windows

    def changed(calls):
        windows, penalties = plan(calls)
        windows[2] ^= 1
        return windows, penalties

    # A different selector still has the right calldata width. Regenerate
    # the proof hints to check that Lean rejects the mismatched request.
    with patch.object(fixed_sends, "call_windows", changed):
        bad = tmp / "bad"
        try:
            compiler.run("build", source, bad, "native")
        except SystemExit as error:
            if "Certificate.lean" not in str(error):
                raise
            assert not bad.exists()
        else:
            raise AssertionError("accepted a shared CALL with the wrong selector")


if __name__ == "__main__":
    for first in (False, True):
        for changed in (False, True):
            pair = images(first_write=first, change_tag=changed)
            if not first and not changed and os.environ.get("FIXED_ANVIL") == "1":
                from allowance_fixture import chain
                with chain.anvil() as node:
                    compare_gas(node, pair)
    with fixed_builds("DSL.Fixed.Peer"), TemporaryDirectory() as temp:
        replay(Path(temp))
    print("Mixed CALL windows, replay, forecast thresholds and selector rejection OK")
