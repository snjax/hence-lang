"""Check the five CREATE addresses and nested calls on a fresh Cancun Anvil."""
from v1_market import (Market, ETH, UNIT, OK, REVERT, address, calldata, chain,
                       check_gas_schedule, images, proposal, raw, result,
                       storage_keys, toolchain)


SENDER = "0xf39fd6e51aad88f6f4ce6ab8827279cfffb92266"
SITES = (
    "0x5fbdb2315678afecb367f032d93f642f64180aa3",
    "0xe7f1725e7734ce288f8367e1bb143e90bb3f0512",
    "0x9fe46736679d2d9a65f0992f2272de9f3c7fa6e0",
    "0xcf7ed3acca5a467e9e704c703e8d87f634fb0fc9",
    "0xdc64a140aa3e981100a9beca4e685f962f0cf6c9",
)


DEPLOY = (231713, 231713, 742708, 742708, 89411)


class Trial(Market):
    def tx(self, group, name, case, *args, **kwargs):
        super().tx(group, name, case, *args, **kwargs)
        if not self.evidence[-1][-1]:
            return
        tx, = self.rpc.call("eth_getBlockByNumber", "latest", False)["transactions"]
        trace = self.rpc.call("debug_traceTransaction", tx, {"tracer": "callTracer"})

        warm = set()

        def visit(node):
            for child in node.get("calls", []):
                tag = child["input"][:10]
                method, = [m for m, sig in self.s.items() if sig == tag]
                gas = int(child["gasUsed"], 16)
                print(name, case, method, gas)
                if method == "getExchange":
                    assert gas == 130
                elif method == "setup":
                    assert gas == (2366 if child.get("error") else 44496)
                elif method == "balanceOf":
                    key = child["to"], child["input"]
                    assert gas == (273 if key in warm else 2273)
                    warm.add(key)
                elif method == "getEthToTokenOutputPrice":
                    assert gas == 7474
                visit(child)

        visit(trace)

    def scenario(self):
        self.historical = False
        self.slots = {t: self.token_slots for t in self.t}
        for p, lp in zip(self.p, self.lp, strict=True):
            keys = storage_keys(self.rpc, True, lp)
            keys["tokenAddress", ()] = 0
            keys["factoryAddress", ()] = 3 << 159
            self.slots[p] = {k: raw(slot) for k, slot in keys.items()}
        self.verify("deployment")

        def check(data, expected, value=0):
            tx = {"from": SENDER, "to": address(self.f), "data": data, "value": hex(value)}
            assert self.rpc.query(tx) == expected, data

        for token, pool in zip(self.t, self.p, strict=True):
            for method in ("getExchange", "setup"):
                data = calldata(self.s, method, (token,))
                check(data[:-2], REVERT)
                check(data[:10]+"1"+data[11:], REVERT)
                check(data, REVERT, 1)
                check(data+"1234", OK if method == "setup" else result(pool))
        check(calldata(self.s, "setup", (0,)), REVERT)
        check("0xffffffff"+"00"*32, REVERT)
        a, b, _ = self.users
        for i in (0, 1):
            self.setup(i)
            self.sub(self.f, self.p[i], "setup", (self.t[i],), REVERT)
            self.tx("registry", "setup", f"repeat-{i}", b, self.f, (self.t[i],), REVERT)
        self.add(0, "first", a, 5*ETH, 0, 500*ETH)
        self.add(1, "second", a, 10*ETH, 0, 200*ETH)
        self.prices(0, "first", UNIT)
        self.prices(1, "second", UNIT)
        self.route("tokenToTokenSwapInput", "unregistered")
        self.route("tokenToTokenSwapInput", "limit")
        self.route("tokenToTokenSwapOutput", "exact")
        self.route("tokenToTokenSwapInput", "exact")
        self.verify("end")


def main():
    if not __debug__:
        raise SystemExit("run without Python -O")
    toolchain.activate()
    with chain.anvil() as rpc:
        check_gas_schedule(rpc)
        _, token, info = images(rpc)
        info.update(users=rpc.call("eth_accounts")[:3])
        assert info["users"][0] == SENDER
        assert int(rpc.call("eth_getTransactionCount", SENDER, "latest"), 16) == 0
        trial = Trial(rpc, info, token, proposal())
        for nonce, (site, deployed) in enumerate(zip(SITES, info["deployed"].values(), strict=True)):
            rlp = bytes.fromhex("d694"+SENDER[2:])+bytes([nonce or 128])
            assert site == "0x"+rpc.keccak(rlp)[-40:] == deployed["address"]
            assert deployed["gas"] == DEPLOY[nonce]
            print(nonce, site, deployed["gas"])
        trial.scenario()
        print("Verified", len(trial.rows), "transactions")


if __name__ == "__main__":
    main()
