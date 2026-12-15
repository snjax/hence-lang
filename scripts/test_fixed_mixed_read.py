"""Build, prove and trace Fixed reads with mixed address and uint256 fields."""
import json
import os
from pathlib import Path
from tempfile import TemporaryDirectory

import fixed_assumed
import fixed_views as compiler
from fixed_fixture import fixed_builds
from test_fixed_remote import reject_candidate


MIXED = """import FormalEVM.DSL.Fixed.Contract
import FormalEVM.DSL.Fixed.Read
open FormalEVM DSL.Fixed DSL.Fixed.Concise

contract MixedQuote (s, msg) {
  state oracle, cached : Nat
  invariant s.oracle < 2^160
  constructor(source : address) => return {oracle := source}
  view stored() : uint256 => s.cached
  view live(owner : address, amount : uint256) : uint256 =>
    readTypedWord s.oracle "quote" [amount : uint256, owner : address, amount : uint256]
  external save(amount : uint256, owner : address) => do
    let x ← readTypedWord s.oracle "quote" [amount : uint256, owner : address, msg.sender : address]
    update s { cached = x }
}
"""

DIRECT = """import FormalEVM.DSL.Fixed.Contract
import FormalEVM.DSL.Fixed.Read
open FormalEVM DSL.Fixed DSL.Fixed.Concise

contract DirectQuote (s, msg) {
  state oracle : Nat
  invariant s.oracle < 2^160
  constructor(source : address) => return {oracle := source}
  view live(n : uint256) : uint256 =>
    readTypedWord s.oracle "quote" [n : uint256, msg.self : address]
}
"""


def build(folder, name, program):
    source, package = folder / (name + ".lean"), folder / name
    source.write_text(program)
    files = compiler.run("build", source, package, "native")
    return source, package, json.loads(files["assumptions.json"])["staticcalls"]


def exercise(rpc, package, direct):
    # This untrusted peer returns its first input word. Check the entire
    # child calldata independently using Anvil's own Keccak and call trace.
    from allowance_fixture import create, encode, hexfile, word
    from fixed_token_fixture import check_call

    sender, owner = rpc.call("eth_accounts")[:2]
    oracle = create(rpc, sender, bytes.fromhex("6004355f5260205ff3"))
    client = create(rpc, sender, hexfile(package / "runtime.hex"),
                    hexfile(package / "creation.hex") + bytes.fromhex(word(oracle)))

    def data(signature, *args):
        return rpc.keccak(signature.encode())[:10] + encode(args)

    def trace(payload, reply, child=None, child_reply=None):
        ok = child is not None
        tx = {"from": sender, "to": client, "gas": hex(500_000), "data": payload}
        assert rpc.query(tx) == (ok, reply)
        receipt = rpc.send(tx)
        assert receipt["status"] == hex(int(ok)) and not receipt["logs"]
        frame = rpc.call("debug_traceTransaction", receipt["transactionHash"], {"tracer": "callTracer"})
        calls = check_call(frame, "CALL", sender, client, payload, reply, ok)
        if ok:
            call, = calls
            assert not check_call(call, "STATICCALL", client, oracle, child, child_reply)
        else:
            assert not calls

    wide, dirty = 2**256 - 1, 2**160
    result = "0x" + word(wide)
    if direct:
        trace(data("live(uint256)", wide), result, data("quote(uint256,address)", wide, client), result)
        return
    trace(data("live(address,uint256)", owner, wide), result,
          data("quote(uint256,address,uint256)", wide, owner, wide), result)
    trace(data("save(uint256,address)", wide, owner), "0x",
          data("quote(uint256,address,address)", wide, owner, sender), result)
    trace(data("live(address,uint256)", dirty, wide), "0x")
    trace(data("save(uint256,address)", 7, dirty), "0x")
    assert rpc.query({"from": sender, "to": client, "data": data("stored()")}) == (True, result)


def main():
    modules = (*fixed_assumed.MODEL, fixed_assumed.LINK, "DSL.Fixed.Peer")
    with fixed_builds(*modules), TemporaryDirectory() as tmp:
        folder = Path(tmp)
        src, mixed, (live, save) = build(folder, "MixedQuote", MIXED)
        assert live["types"] == ["address", "uint256"] and live["args"] == ["arg1", "arg0", "arg1"]
        assert save["types"] == ["uint256", "address"] and save["args"] == ["arg0", "arg1", "sender"]
        assert live["tag"] != save["tag"]
        src2, direct, (lookup,) = build(folder, "DirectQuote", DIRECT)
        assert lookup["types"] == ["uint256"] and lookup["args"] == ["arg0", "self"]
        if os.environ.get("FIXED_ANVIL") == "1":
            from allowance_fixture import chain
            with chain.anvil() as rpc:
                exercise(rpc, mixed, False)
                exercise(rpc, direct, True)
            print("Cancun traced mixed and direct reads, including dirty addresses and maximum uint256")
        # Only the second overload writes to cached. Verify the original package
        # again and derive a conditional bound from its exact external ABI.
        fixed_assumed.prove(src, "cached <= 100", ["quote(uint256,address,address)<=100"],
                            folder / "Bound.lean", mixed, trust="native")
        refused = folder / "WrongOverload.lean"
        try:
            fixed_assumed.prove(src, "cached <= 100", ["quote(uint256,address,uint256)<=100"], refused)
        except SystemExit as exc:
            if "omega could not prove" not in str(exc):
                raise
        else:
            raise AssertionError("the view overload cannot constrain the writing overload")
        assert not refused.exists()
        # Regenerate both image and proof with a missing or overzealous width check.
        reject_candidate(src, folder / "missing", index=1, types=["uint256", "uint256"])
        reject_candidate(src2, folder / "extra", index=0, types=["address"])


if __name__ == "__main__":
    main()
