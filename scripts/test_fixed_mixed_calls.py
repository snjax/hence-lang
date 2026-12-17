"""Check mixed CALL sharing, per-method pricing and independent Lean replay."""
from dataclasses import replace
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
    tag = None if change_tag else take["tag"]
    assert windows == {2: fixed_sends.CallWindow(tag, (0, int(not first_write)))}
    overhead = 43 + int(first_write and tag is not None)
    assert costs == {"east": -overhead, "west": -overhead}

    def build(**kw):
        return fixed_update_image.compile_runtime(fixed_updates.Updates([]), methods=methods, sends=rows, **kw)

    shared, direct = build(expected_calls=0), build(expected_calls=10_000)
    assert shared.code.count(b"\x5a\xf1") == 1 and direct.code.count(b"\x5a\xf1") == 2
    assert shared.code.count(bytes.fromhex("abc12345")) == 1
    if first_write and not change_tag:
        plan = fixed_sends.call_windows
        with patch.object(fixed_sends, "call_windows", lambda *a, **kw: plan(*a, **kw, share_first=False)):
            old = build(expected_calls=0)
        assert len(shared.code) < len(old.code)
        assert build(match_code=old.code) == old
    assert len(shared.code) < len(direct.code)
    for image in (shared, direct):
        assert build(match_code=image.code) == image
        for pc in image.body_pc:
            trace = lift_remote.trace(image.code, pc, effects=True, mixed=True)
            assert trace.count(".move .direct ") == 2 and trace.count("(.direct ") == 1
    delta = fixed_dispatch.deployment(direct.code, None) - fixed_dispatch.deployment(shared.code, None)
    crossover = (delta + overhead-1)//overhead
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


def compare_gas(rpc, pair, *, reads=False, first_write=False):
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
            if first_write:
                first, read = read, first
            assert not check_call(read, "STATICCALL", client, peers[i], "0xe1e2e3e4", TRUE)
            payload = "0xabc12345"+word(owner)
            assert not check_call(first, "CALL", client, peers[1-i], payload+word(client if first_write else 1), TRUE)
            assert not check_call(last, "CALL", client, peers[i], payload+word(1), TRUE)
        assert gas[0] - gas[1] == ((58, 69)[i] if reads else 43+int(first_write)), gas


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


def repeated_argument():
    # Only arithmetic, CALL arguments and the final checked debit count.
    # The earlier guard must not force the cache across a failed read.
    n = ["arg", 0]
    pay = dict(target=1, tag=0xabc12345, args=["arg0", "temp1"], before=[["add", n, ["temp", 0]]])
    effect = dict(tests=[["sub", ["slot", 2], n]], writes=[[2, ["temp", 2]]], logs=[])
    row = dict(name="settle", types=["uint256"], reads=[0], writes=[], target=0,
               tag=0xe1e2e3e4, args=["self"], before=[["lt", ["lit", 0], n]], following=[pay], effect=effect)

    def build(**kw):
        return fixed_update_image.compile_runtime(fixed_updates.Updates([]), methods={"settle": (0xb3d55660, 1, False)},
                                                  sends=[row], **kw)

    with patch.object(fixed_sends, "retained_arguments", return_value=set()):
        old = build()
    current = build()
    assert len(current.code) == len(old.code) - 3
    for image in (old, current):
        assert build(match_code=image.code) == image
        trace = lift_remote.trace(image.code, image.body_pc[0], effects=True, mixed=True, arithmetic=True)
        assert trace.count(".next .input") == (2 if image == current else 4)
        assert trace.split("(.direct ")[0].count(".next .input") == 1
    # An opt-in placement can retain the word at the earlier entry guard.
    # The ordinary profile and its byte-for-byte replay stay available.
    def check_guard():
        plain = build(expected_calls=100)
        guarded = build(expected_calls=100, guard_args=True)
        assert len(guarded.code) < len(plain.code)
        assert build(match_code=guarded.code) == guarded
        assert build(match_code=plain.code) == plain
        lifted = lift_remote.trace(guarded.code, guarded.body_pc[0], effects=True, mixed=True, arithmetic=True)
        assert lifted.count(".next .input") == 1
        assert lifted.split("(.direct ")[0].count(".next .input") == 1

    check_guard()
    for flag, text in [(True, "build hint"), (1, "boolean")]:
        try:
            build(match_code=current.code, guard_args=flag)
        except ValueError as error:
            assert text in str(error)
        else:
            raise AssertionError("accepted argument placement hint for archived bytecode")
    # Leaving this argument in the common continuation must take priority.
    call = fixed_sends.Send.parse(row)
    assert not fixed_sends.retained_arguments(call, 1, [call, replace(call, name="second")])
    # Only two uses after the guard no longer justify caching.
    pay["args"] = ["temp1"]
    assert not fixed_sends.retained_arguments(fixed_sends.Send.parse(row), 1)
    check_guard()
    row["before"].append(["le", n, ["slot", 2]])
    check_guard()  # The upper bound must still be loaded once, before GT.
    # Without arithmetic, three physical uses including the checked
    # caller input and the commit still justify one retained word.
    del pay["before"]
    pay["args"] = ["arg0"]
    row["effect"] = dict(tests=[], writes=[[2, n]], logs=[])
    check_guard()
    # Two uses and one real load repeated in unchanged request memory
    # cannot justify caching the word across the first child.
    row["following"].append(dict(pay))
    row["effect"]["writes"] = [[2, ["temp", 0]]]
    assert build(guard_args=True) == build()


def caller_snapshot(first="add", second="add", *, reverse=False):
    # The caller's entry and the scalar supply are staged simultaneously.
    # The quota and the peer should each be loaded only once.
    slot, n = ["slot", 2], ["arg", 0]
    payment = dict(target=0, tag=0xabc12345, args=["sender", "temp1"],
                   before=[["div", ["temp", 0], slot]])
    effect = dict(tests=[[first, ["slot", 3], n], [second, slot, n]],
                  writes=[[2, ["temp", 3]], [3, ["temp", 2]]], logs=[])
    if reverse:
        effect["writes"].reverse()
    row = dict(name="mint", types=["uint256"], reads=[0], writes=[], target=0,
               tag=0xe1e2e3e4, args=["self"], before=[["lt", ["lit", 0], slot]],
               following=[payment], senderBase=3, effect=effect)

    def build(**kw):
        return fixed_update_image.compile_runtime(fixed_updates.Updates([]), methods={"mint": (0xb3d55660, 1, False)},
                                                  sends=[row], **kw)

    emit = fixed_sends.emit
    with patch.object(fixed_sends, "emit", lambda *a, **kw: emit(*a, **(kw | dict(cache_books=False)))):
        old = build()
    with patch.object(fixed_sends, "_paired_effect", return_value=None):
        saved = build()
    current = build()
    assert len(saved.code) < len(old.code)
    assert current == saved if reverse else len(current.code) < len(saved.code)
    for image in (old, saved, current):
        assert build(match_code=image.code) == image
        trace = lift_remote.trace(image.code, image.body_pc[0], effects=True, mixed=True, arithmetic=True)
        assert trace.count(".next .load") == (6 if image == old else 3)
        assert (".calc .div " in trace) == (image == old)
        # Both checked transitions must precede the first storage write.
        start = trace.index(f".calc .{first} ")
        assert trace.index(f".calc .{second} ", start + 1) < trace.index(".op .store ")
        assert trace.count(".op .store ") == 2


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


def snapshot_facts():
    n, a, b = ["arg", 0], ["slot", 1], ["slot", 2]
    tests = [["div", n, a], ["div", n, b], ["divUp", n, a]]
    # Only the identical snapshot may inherit a nonzero fact. A second
    # SLOAD of the same slot or a different cached slot still needs a guard.
    for saved, guards in (((), 3), ((tuple(b),), 3), ((tuple(a), tuple(b)), 2)):
        parts = fixed_updates.requirements(tests, "fail", retained=saved, positive=set())
        assert sum("fail" in part for part in parts) == guards


def guarded_calls(rpc, files):
    from allowance_fixture import create, encode, word
    from fixed_token_fixture import TRUE, TokenChain, check_call
    chain = TokenChain(rpc)
    owner = chain.deployer
    # Return 10 for a one-argument read, true for a two-argument payment.
    peer = create(rpc, owner, bytes.fromhex("366024146009026001015f5260205ff3"))
    init, code = (bytes.fromhex(files[f"{key}.hex"]) for key in ("creation", "runtime"))
    read, pay, settle, redeem = (rpc.keccak(s.encode())[:10] for s in
        ("balanceOf(address)", "pay(address,uint256)", "settle(uint256)", "redeem(uint256)"))

    def deploy(quota):
        return create(rpc, owner, code, init+bytes.fromhex(encode((peer, quota))))

    empty, funded = deploy(0), deploy(3)

    def run(client, method, n, last, due=None, *, early=False):
        children = chain.send(owner, client, method+word(n), ok=due is not None)
        assert int(rpc.call("eth_getStorageAt", client, "0x2", "latest"), 16) == last
        if early:
            assert not children
            return
        balance, *payments = children
        assert not check_call(balance, "STATICCALL", client, peer, read+word(client), "0x"+word(10))
        if due is None:
            assert not payments
        else:
            payment, = payments
            assert not check_call(payment, "CALL", client, peer, pay+encode((owner, due)), TRUE)

    for n in (0, 7):
        run(empty, settle, n, 0)
        run(empty, redeem, n, 0, early=True)
    run(funded, settle, 0, 3, 0)
    run(funded, settle, 7, 3, 3)
    run(funded, redeem, 0, 3, early=True)
    run(funded, redeem, 5, 16, 17)
    run(funded, redeem, 2**256-1, 16)


def guarded_arithmetic(tmp):
    source = tmp / "CachedArithmetic.lean"
    source.write_text("""import FormalEVM.DSL.Fixed.CheckedMax
import FormalEVM.DSL.Fixed.Contract
import FormalEVM.DSL.Fixed.Peer
open FormalEVM DSL.Fixed DSL.Fixed.Concise DSL.Fixed.Peer

interface Asset {
  view balanceOf(address) : uint256
  external pay(address, uint256) : bool
}

contract CachedArithmetic (s, msg) {
  state asset : address
  state quota, last : Nat
  constructor(token : address, q : uint256) => return { asset := token, quota := q }
  external settle(n : uint256) => do
    let amount ← readFrom s.asset Asset.balanceOf(msg.self)
    let due ← checkedMin (n ≤ due * s.quota)
    requireTrue s.asset Asset.pay(msg.sender, due)
    let total ← checked (amount / s.quota)
    update s { last = total }
  external redeem(n : uint256) => do
    require (0 < n ∧ 0 < s.quota)
    let amount ← readFrom s.asset Asset.balanceOf(msg.self)
    let due ← checkedMin (n * amount ≤ due * s.quota)
    requireTrue s.asset Asset.pay(msg.sender, due)
    let total ← checked (amount * n / s.quota)
    update s { last = total }
}
""")
    files = compiler.run("build", source, tmp / "arithmetic", "native")
    hints = files["Certificate.lean"]
    assert hints.count("theorem moveStep") == 2
    assert "⟨moveStep0.1, ⟨moveStep1.1, True.intro⟩⟩" in hints
    assert "((callTraces.drop 1).take 1)" in hints
    assert hints.count(".calc .div ") == 1 and ".calc .mul " not in hints
    assert hints.count("(.binary .div)") == 5  # Two MUL witnesses plus three quotients.
    emit = fixed_sends.emit

    def prior(*args, **kw):
        return emit(*args, **(kw | dict(reuse_checks=False)))

    archive = tmp / "prior"
    with patch.object(fixed_sends, "emit", prior):
        old = compiler.generate_package("build", source, archive, "native", source.read_text(), mixed_built=True)
    assert len(old["runtime.hex"]) - len(files["runtime.hex"]) == 2*(7*3 + 5*2)
    archive.mkdir()
    for name, data in old.items():
        (archive / name).write_text(data)
    def reconstruct(action="verify"):
        return compiler.generate_package(action, source, archive, "native", source.read_text(), mixed_built=True)

    assert reconstruct() == old
    legacy = reconstruct("renew")
    assert "theorem moveStep" not in legacy["Certificate.lean"]
    assert old | {"Certificate.lean": legacy["Certificate.lean"]} == legacy
    for proof in (legacy["Certificate.lean"], compiler.inline_semantics(legacy["Certificate.lean"])):
        (archive / "Certificate.lean").write_text(proof)
        assert reconstruct() == legacy | {"Certificate.lean": proof}
    (archive / "Certificate.lean").write_text(old["Certificate.lean"].replace("drop 1", "drop 0", 1))
    try:
        reconstruct()
    except ValueError as error:
        assert "Certificate.lean" in str(error)
    else:
        raise AssertionError("accepted a duplicated method witness")
    if os.environ.get("FIXED_ANVIL") == "1":
        from allowance_fixture import chain
        with chain.anvil() as node:
            guarded_calls(node, files)

    # Re-lift a candidate that incorrectly skips the *first* guard too.
    original = fixed_updates.requirements

    def omitted(*args, **kw):
        for part in original(*args, **kw):
            yield part.replace("DUP2 SWAP1 DIV SWAP1 ISZERO @reject JUMPI", "DIV")

    with patch.object(fixed_updates, "requirements", omitted):
        bad = tmp / "unguarded"
        try:
            compiler.run("build", source, bad, "native")
        except SystemExit as error:
            if "Certificate.lean" not in str(error):
                raise
            assert not bad.exists()
        else:
            raise AssertionError("accepted a zero denominator after deleting its only guard")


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
    early = compiler.generate_package("build", source, None, "native", source.read_text(), mixed_built=True,
                                      guard_args=True)
    assert len(early["runtime.hex"]) < len(files["runtime.hex"])
    compiler.replay(early, "native")
    plan = fixed_sends.call_windows

    def changed(calls, **options):
        windows, penalties = plan(calls, **options)
        windows[2] = replace(windows[2], tag=windows[2].tag ^ 1)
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
    snapshot_facts()
    repeated_argument()
    caller_snapshot()
    caller_snapshot("sub", "sub")
    caller_snapshot("sub", "add")
    caller_snapshot(reverse=True)
    early = settlement()
    late = settlement(late=True)
    settlement(after=True)
    settlement(padding=9)
    for first in (False, True):
        for changed in (False, True):
            pair = images(first_write=first, change_tag=changed)
            if not changed and os.environ.get("FIXED_ANVIL") == "1":
                from allowance_fixture import chain
                with chain.anvil() as node:
                    compare_gas(node, pair, first_write=first)
                    if not first:
                        compare_gas(node, reads, reads=True)
                        compare_slots(node, early)
                        compare_slots(node, late)
    with fixed_builds("DSL.Fixed.Peer"), TemporaryDirectory() as temp:
        replay(Path(temp))
        guarded_arithmetic(Path(temp))
    print("Mixed CALL windows, slot reuse, arithmetic guards, replay, forecast thresholds and selector rejection OK")
