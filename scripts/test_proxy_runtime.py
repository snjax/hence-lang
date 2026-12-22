"""Exercise bounded Auto migration proposals. Use --anvil for Cancun transactions."""
import argparse
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

import auto
import auto_migration
import auto_proxy
from auto_ast import initial_plan
from auto_tune import sandbox
from gas_meter import intrinsic
from inventory_boot import creation
from proxy_runtime import Layout
from segments import boundaries
from test_auto import sample
from verify_auto import WORK, checked_image, literal, parse


class Relocation(unittest.TestCase):
    def test_destinations(self):
        # PUSH data can contain fake jumps, including in the width table.
        marker = int.from_bytes(bytes.fromhex("5b604f5756" * 4), "big")
        addresses = marker, marker+1, marker+2
        cells = bytes.fromhex("5b604f57" * 8)
        for mode, shift in (("high", 46), ("low", 49)):
            for base in (0, 5):
                plan = Layout(mode, cells, base)
                self.assertEqual(plan.shift, shift)
                for wide in (False, True):
                    code = plan.relay(*addresses, wide)
                    self.assertEqual(code[base+17:base+17+len(plan.block)], plan.block)
                    self.assertEqual(code[plan.delegate_pc], 0xf4)
                    self.assertEqual(code[plan.admin_pc+3:plan.admin_pc+23], marker.to_bytes(20))
                    self.assertEqual(code[plan.reject:plan.reject+4], bytes.fromhex("5b5f5ffd"))
                    pcs = list(boundaries(code))[:-1]
                    jumps = [code[pc-1] for pc in pcs if code[pc] in (0x56, 0x57)]
                    expected = [plan.admin_pc, plan.failure_pc(wide), plan.reject]
                    self.assertEqual(jumps, ([plan.reject] if base else []) + expected)
                    self.assertEqual(set(jumps), {pc for pc in pcs if code[pc] == 0x5b})
                    if not base:
                        prefix = plan.prefix(*addresses, wide)
                        self.assertEqual(len(prefix), plan.entry)
                        self.assertEqual(prefix[:113+shift], code[:113+shift])
                        self.assertEqual(prefix[-4:], bytes([0x5b, 0x60, plan.reject, 0x57]))
                        self.assertEqual(prefix[117+shift], plan.entry-4)

    def test_migration_boundaries(self):
        cells = bytes([4]*32)
        route = 100, 301, 302
        with self.assertRaises(ValueError):
            Layout("high", cells, 5).runtime(route, b"\0")
        for mode in ("high", "low"):
            plan = Layout(mode, cells)
            room = 24576 - plan.entry - len(auto_proxy.COMMIT)
            body = bytes.fromhex("625b575650").ljust(room, b"\x00") + b"\0"
            code = plan.runtime(route, body)
            self.assertEqual(len(code), 24576)
            self.assertEqual(code[plan.entry:], body[:-1] + auto_proxy.COMMIT)
            with self.assertRaises(ValueError):
                plan.runtime(route, b"\x5f" + body)
            with self.assertRaises(ValueError):
                plan.runtime(route, b"\x5f")
            with self.assertRaises(ValueError):
                plan.runtime((100, 301, 301), b"\0")


# gain(uint256) and totalAssets() share high bucket 0 but need 36 and 4 bytes.
SMALL = b"""contract Small {
  state assets: UInt
  constructor() { assets = 17 }
  external view totalAssets() = assets
}"""
NEXT = SMALL.replace(b"\n}", b"\n  external view gain(n: UInt) = n\n}")


def stage(folder, raw, **options):
    folder.mkdir()
    doc = parse(raw, direct=True)
    auto.prepare(folder, raw, doc, **options)
    return doc, checked_image(folder, doc), literal(folder, "creation.hex", 49152)


def wire(data):
    return "0x" + data.hex()


def deploy(rpc, sender, init, code):
    receipt = rpc.send({"from": sender, "data": wire(init), "gas": hex(1_000_000)})
    assert receipt["status"] == "0x1"
    addr = receipt["contractAddress"]
    assert rpc.call("eth_getCode", addr, "latest") == wire(code)
    return addr, int(receipt["gasUsed"], 16)


def migrations(folder, rpc, isolated, ledger):
    sender, admin = rpc.call("eth_accounts")[:2]
    member = int(sender, 16)
    if ledger:
        raw = sample("ShareLedger")
        options = dict(router="linear", pinned={"assets": 1, "issued": 0})
    else:
        raw = SMALL
        options = dict(pinned={"assets": 4})
    slots = {"assets": 0, "issued": 1} if ledger else {"assets": 0}
    old, first, init = stage(folder / "first", raw, pinned=slots)
    new, second, next_init = stage(folder / "next", raw if ledger else NEXT, **options)
    plan = Layout.propose(old, new)
    assert plan.mode == ("high" if ledger else "low")
    sites = [deploy(rpc, sender, ctor, img.runtime)[0] for ctor, img in ((init, first), (next_init, second))]
    route = tuple(int(addr, 16) for addr in (admin, *sites))
    body = auto_migration.runtime(first, second, proxy=route)
    boot = initial_plan(old["ast"]["contract"], first.slots, first.packing, first.banks)
    keys = (0, 1, (1 << 160) + member, auto_proxy.TAG) if ledger else (0, 4, auto_proxy.TAG)

    def run(bounded):
        code = plan.runtime(route, body) if bounded else auto_proxy.runtime(route, body)
        init = creation(boot, first.slots, code, reject=plan.reject if bounded else 79)
        proxy, cost = deploy(rpc, sender, init, code)
        views = []
        print("ShareLedger" if ledger else "Small", plan.mode if bounded else "classic",
              len(code), "runtime bytes,", cost, "deployment gas", flush=True)

        def state():
            return tuple(int(rpc.call("eth_getStorageAt", proxy, hex(k), "latest"), 16) for k in keys)

        def call(signature, *args, result=None, caller=sender, gas=120000):
            tag = bytes.fromhex(rpc.keccak(signature.encode())[2:10])
            data = tag + b"".join(x.to_bytes(32, "big") for x in args)
            before = state()
            admin_call = signature == "upgrade()"

            def send(payload):
                # The caller pays the data charge separately, leaving the same frame budget.
                base = intrinsic(payload)
                tx = {"from": caller, "to": proxy, "data": wire(payload), "gas": hex(base+gas)}
                receipt = rpc.send(tx)
                trace = rpc.call("debug_traceTransaction", receipt["transactionHash"], {"tracer": "callTracer"})
                child = None
                if admin_call:
                    assert not trace.get("calls")
                else:
                    child, = trace["calls"]
                    assert child["type"] == "DELEGATECALL" and child["to"] == sites[before[-1]]
                    assert child["input"] == wire(data if bounded else payload)
                assert not receipt["logs"]
                return (receipt["status"] == "0x1", trace.get("output", "0x"), state(),
                        int(receipt["gasUsed"], 16) - base, child)

            with isolated(rpc):
                padded = send(data + b"\xaa"*4096)
            bare = send(data)
            assert bare[0] == (result is not None)
            if result is None:
                assert bare[2] == before
            elif result == ():
                assert bare[1] == "0x"
            else:
                assert bare[1] == wire(result.to_bytes(32, "big"))
            if bounded or admin_call:
                assert bare == padded, signature
            if signature == "totalAssets()":
                if not bounded:
                    assert not padded[0] and padded[2] == before
                    assert int(padded[4]["gas"], 16) < int(bare[4]["gas"], 16)
                views.append(bare[3])
            if bounded and not admin_call and result is not None:
                # No short input may be padded into a valid ABI method.
                for i in range(len(data)):
                    short = wire(data[:i])
                    request = {"to": proxy, "from": caller, "data": short, "gas": hex(500000)}
                    trace = rpc.call("debug_traceCall", request, "latest", {"tracer": "callTracer"})
                    assert "error" in trace and trace["calls"][0]["input"] == short

        assets, issued = 17, 5

        def expected(version):
            # Both snapshots must be taken before any migration write.
            other = issued if ledger else 0
            slots = (other, assets) if version else (assets, other)
            return slots + ((issued, version) if ledger else (version,))

        for version in range(2):
            assert state() == expected(version)
            call("totalAssets()", result=assets, gas=7500)
            if ledger:
                call("totalUnits()", result=issued)
                call("balanceOf(address)", member, result=issued)
                call("withdraw(uint256)", 0)
                deposit = (assets+issued-1)//issued
                call("mint(uint256,uint256)", 1, 4, result=deposit)
                assets, issued = assets+deposit, issued+1
                assert state() == expected(version)
                burned = (issued+assets-1)//assets
                call("withdraw(uint256)", 1, result=burned)
                assets, issued = assets-1, issued-burned
                assert state() == expected(version)
                paid = assets//issued
                call("redeem(uint256)", 1, result=paid)
                assets, issued = assets-paid, issued-1
            else:
                call("gain(uint256)", 123, result=123 if version else None)
            assert state() == expected(version)
            call("upgrade()")
            call("upgrade()", caller=admin, result=None if version else ())
        return views

    with isolated(rpc):
        classic = run(False)
    bounded = run(True)
    assert bounded == [value + plan.extra_gas for value in classic]
    print("totalAssets() before/after upgrade", classic, "->", bounded, flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--anvil", action="store_true", help="also deploy and replay both migrations")
    args = parser.parse_args()
    if not __debug__:
        parser.error("run without -O")
    suite = unittest.defaultTestLoader.loadTestsFromTestCase(Relocation)
    if not unittest.TextTestRunner().run(suite).wasSuccessful():
        raise SystemExit(1)
    if args.anvil:
        WORK.mkdir(exist_ok=True)
        with sandbox() as (rpc, isolated, _):
            for ledger in (False, True):
                with TemporaryDirectory(dir=WORK) as tmp:
                    migrations(Path(tmp), rpc, isolated, ledger)
