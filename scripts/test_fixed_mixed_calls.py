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


def read_pair(*, context="self", different=False):
    rows = []
    for i, name in enumerate(("one", "two")):
        read = dict(target=0, tag=0xe1e2e3e4 + i*int(different), args=[context if i else "self"])
        pay = dict(target=i, tag=0xaabbccdd+i, args=["sender", "temp1"])
        rows.append(dict(read, name=name, types=[], writes=[], reads=[0, 1],
                         following=[dict(read, target=1), pay]))
    methods = {r["name"]: (0xb3d55660+i, 0, False) for i, r in enumerate(rows)}
    windows, costs = fixed_sends.read_windows([fixed_sends.Send.parse(r) for r in rows], (), ())
    if context != "self" or different:
        assert not windows and not costs
        return
    assert list(windows) == [(0xe1e2e3e4, ("self",))]
    assert costs == {"one": -58, "two": -69}

    def build(**kw):
        return fixed_update_image.compile_runtime(fixed_updates.Updates([]), methods=methods, sends=rows, **kw)

    shared, direct = build(expected_calls=0), build(expected_calls=10_000)
    assert shared.code.count(b"\x5a\xfa") == 1 and direct.code.count(b"\x5a\xfa") == 4
    for image in (shared, direct):
        assert build(match_code=image.code) == image
        for pc in image.body_pc:
            trace = lift_remote.trace(image.code, pc, effects=True, mixed=True)
            assert trace.count(".move .direct ") == 1 and trace.count("(.direct ") == 2
    return shared, direct


def compare_gas(rpc, pair, *, reads=False):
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
            if reads:
                for frame, peer in ((read, peers[0]), (first, peers[1])):
                    assert not check_call(frame, "STATICCALL", client, peer, "0xe1e2e3e4"+word(client), TRUE)
                payload = f"0x{0xaabbccdd+i:08x}"+word(owner)+word(1)
                assert not check_call(last, "CALL", client, peers[i], payload, TRUE)
                continue
            assert not check_call(read, "STATICCALL", client, peers[i], "0xe1e2e3e4", TRUE)
            payload = "0xabc12345"+word(owner)+word(1)
            for frame, peer in ((first, peers[1-i]), (last, peers[i])):
                assert not check_call(frame, "CALL", client, peer, payload, TRUE)
        assert gas[0] - gas[1] == ((58, 69)[i] if reads else 43), gas


def settlement(*, late=False, padding=0, after=False):
    # The same body serves two providers with different peers and quotas.
    # Keep the read result, guard, request and final write in the same frame.
    rows = []
    for i, name in enumerate(("one", "two")):
        slot, n, amount = ["slot", 2+i], ["arg", 0], ["temp", 0]
        guards = [["lt", ["lit", 0], n], ["le", n, slot]]
        before = guards if not late and not after else []
        middle = (guards if late else []) + [["add", n if after else slot, amount]]
        middle += [["add", n, n]] * padding
        payment = dict(target=i, tag=0xabc12345, args=["temp1"], before=middle)
        commit = dict(tests=(guards if after else []) + [["sub", slot, amount]],
                      writes=[[2+i, ["temp", 2+padding]]], logs=[])
        rows.append(dict(name=name, types=["uint256"], reads=[0], writes=[], target=i,
                         tag=0xe1e2e3e4, args=[], before=before, following=[payment], effect=commit))
    methods = {r["name"]: (0xb3d55660+i, 1, False) for i, r in enumerate(rows)}

    def build(**kw):
        return fixed_update_image.compile_runtime(fixed_updates.Updates([]), methods=methods, sends=rows, **kw)

    with patch.object(fixed_sends, "_mixed_slots", return_value=set()):
        old = build()
    current = build()
    if padding:
        assert current == old
        return
    assert len(current.code) <= len(old.code)
    for image in (old, current):
        assert build(match_code=image.code) == image
        for pc in image.body_pc:
            trace = lift_remote.trace(image.code, pc, effects=True, mixed=True, arithmetic=True)
            assert trace.count(".next .load") == (2 if image == current else 4 - int(after)), trace
            if late or after:
                # Never hoist a read over a call or failed check.
                assert trace.index("(.direct ") < trace.rindex(".next .load")
                if after:
                    assert trace.index("(.move ") < trace.rindex(".next .load")
    return old, current


def compare_slots(rpc, images):
    from allowance_fixture import create, word
    from backend.constructor import creation
    from fixed_token_fixture import TRUE, check_call
    owner = rpc.call("eth_accounts")[0]
    peers = [create(rpc, owner, bytes.fromhex("60015f5260205ff3")) for _ in range(2)]
    slots = [(i, "addr", int(a, 16)) for i, a in enumerate(peers)] + [(2, "lit", 7), (3, "lit", 11)]
    clients = [create(rpc, owner, out.code, creation(out.code, [], slots)) for out in images]
    for i in (0, 1):
        gas = []
        for client in clients:
            tx = dict(to=client, gas=hex(200_000), data=f"0x{0xb3d55660+i:08x}"+word(2))
            receipt = rpc.send({"from": owner, **tx})
            assert receipt["status"] == "0x1"
            gas.append(int(receipt["gasUsed"], 16))
            trace = rpc.call("debug_traceTransaction", receipt["transactionHash"], {"tracer": "callTracer"})
            read, transfer = trace["calls"]
            assert not check_call(read, "STATICCALL", client, peers[i], "0xe1e2e3e4", TRUE)
            assert not check_call(transfer, "CALL", client, peers[i], "0xabc12345"+word(8+4*i), TRUE)
            for j in (0, 1):
                actual = rpc.call("eth_getStorageAt", client, hex(2+j), "latest")
                assert int(actual, 16) == 7 + 4*j - int(j <= i)
        assert gas[0] - gas[1] == 197, gas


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
  state quota : Nat
  constructor(first : address, second : address, q : uint256) => return { left := first, right := second, quota := q }
  external settle(n : uint256) => do
    require (0 < n ∧ n ≤ s.quota)
    let amount ← readFrom s.left Asset.balanceOf(msg.self)
    let due ← checked (s.quota + amount)
    requireTrue s.left Asset.pay(msg.sender, due)
    requireTrue s.right Asset.pay(msg.sender, n)
    update s { quota -= n }
}
""")
    files = compiler.run("build", source, tmp / "pair", "native")
    runtime = bytes.fromhex(files["runtime.hex"])
    assert runtime.count(b"\x5a\xf1") == 1
    assert runtime.count(bytes.fromhex("600254")) == 1  # The single load of quota.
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
    reads = read_pair()
    read_pair(context="sender")
    read_pair(different=True)
    early = settlement()
    late = settlement(late=True)
    settlement(after=True)
    settlement(padding=9)
    for first in (False, True):
        for changed in (False, True):
            pair = images(first_write=first, change_tag=changed)
            if not first and not changed and os.environ.get("FIXED_ANVIL") == "1":
                from allowance_fixture import chain
                with chain.anvil() as node:
                    compare_gas(node, pair)
                    compare_gas(node, reads, reads=True)
                    compare_slots(node, early)
                    compare_slots(node, late)
    with fixed_builds("DSL.Fixed.Peer"), TemporaryDirectory() as temp:
        replay(Path(temp))
    print("Mixed CALL windows, slot reuse, replay, forecast thresholds and selector rejection OK")
