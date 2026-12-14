"""CREATE deployments shared by single-package and differential measurements."""
import json

from run import chain, hexfile, intrinsic
from v1 import SUPPLY, amount, digest

ANVIL = "0xf39fd6e51aad88f6f4ce6ab8827279cfffb92266"
STABLE = ["coinA", "coinB", "coinC", "pool"]
PAIR = ["assetA", "assetB", "pool"]


def net_permille(manifest, name):
    project = manifest.get("project", {})
    if "netPermille" not in project:
        return 997
    n = project["netPermille"]
    assert name in ("V1", "Liquidity") and type(n) is int and 343 <= n < 1000 and project["feePermille"] == 1000-n
    return n


class Package:
    def __init__(self, folder):
        manifest = json.loads((folder / "manifest.json").read_text())
        self.name, = [name for name in ("Liquidity", "V1", "Stable")
                      if (folder / (name.lower() + ".creation.hex")).exists()]
        self.net_permille = net_permille(manifest, self.name)
        self.order = STABLE if self.name == "Stable" else PAIR
        assert manifest["create"] == {"sender": ANVIL, "nonce": 0, "order": self.order}
        self.addresses = {key: manifest["addresses"][key] for key in self.order}
        self.price = manifest["pool_deploy_gas_empty_access_list"]
        self.hashes = {}

        def image(key):
            code = hexfile(folder / (key + ".hex"))
            self.hashes[key] = digest(code)
            assert self.hashes[key] == manifest["sha256"][key], key
            return code

        def pair(profile):
            return image(profile + ".creation"), image(profile + ".runtime")

        self.candidate = pair(self.name.lower())
        token = pair("token")
        if self.name == "Stable":
            six = pair("six")
            self.tokens = [token, six, six]
        else:
            self.tokens = [token, token]

    def deploy(self, h, pool=None):
        # Use the same pool creation gas limit for all compiler comparisons.
        # A standalone candidate run additionally tests its exact gas limit.
        rpc = h.rpc
        assert h.owner == ANVIL
        gas = {}
        images = self.tokens + [self.candidate if pool is None else pool]
        for nonce, (key, (creation, runtime)) in enumerate(zip(self.order, images, strict=True)):
            address = self.addresses[key]
            assert rpc.call("eth_getTransactionCount", ANVIL, "latest") == hex(nonce)
            assert rpc.call("eth_getTransactionCount", address, "latest") == "0x0"
            assert rpc.call("eth_getCode", address, "latest") == "0x"
            tx = h.tx(None, "0x" + creation.hex())
            if key == "pool":
                price = self.price if pool is None else None
                logs = []
            else:
                # Token.Creation.cost for a cold balance, plus init and deposit costs.
                price = (intrinsic(creation) + 32_000 + 2*((len(creation)+31)//32)
                         + 24_121 + 200*len(runtime))
                logs = [h.event(address, "Transfer", [0, ANVIL], SUPPLY)]
            assert rpc.query(dict(tx, value="0x1")) == (False, "0x")
            if price is not None:
                tx["gas"] = hex(price)
            receipt = rpc.send(tx)
            assert receipt["status"] == "0x1" and receipt["contractAddress"] == address, receipt
            assert chain.logs(receipt) == logs
            if price is not None:
                assert amount(receipt) == price
            assert rpc.call("eth_getCode", address, "latest") == "0x" + runtime.hex()
            assert rpc.call("eth_getTransactionCount", address, "latest") == "0x1"
            gas[key] = amount(receipt)
        assert rpc.call("eth_getTransactionCount", ANVIL, "latest") == hex(len(images))
        if pool is None or pool == self.candidate:
            assert gas["pool"] == self.price
        return gas
