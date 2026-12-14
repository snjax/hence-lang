"""Run a generated FixedToken and optionally the Stable pool on an isolated Cancun node."""
import argparse
import hashlib
import json
from pathlib import Path

from erc20 import SELECTORS, check_decoder
from run import chain, check_gas_schedule, hexfile, isolated, toolchain
from stable import A, BACKEND, MAX, Profile, SUPPLY, words


class Mixed(Profile):
    def __init__(self, rpc, six):
        super().__init__(rpc)
        self.six = six
        self.ids["decimals"] = rpc.keccak(b"decimals()")[:10]

    def tokens(self, pool, assets):
        # Anvil's CREATE addresses differ from those in the pool. Execute each
        # constructor first, then copy its resulting code and funded slot to
        # the address fixed by the specification.
        key = self.rpc.keccak(bytes.fromhex(words(self.owner, 0)[2:]))
        for asset in assets:
            init, expected = ([hexfile(BACKEND / f"token.{kind}.hex") for kind in ("creation", "runtime")]
                              if asset == A else self.six)
            rc = self.rpc.send(self.tx(None, "0x" + init.hex()))
            assert rc["status"] == "0x1"
            at = rc["contractAddress"]
            assert chain.logs(rc) == [self.event(at, "Transfer", [0, self.owner], SUPPLY)]
            code = bytes.fromhex(self.rpc.call("eth_getCode", at, "latest")[2:])
            assert code == expected
            balance = self.rpc.call("eth_getStorageAt", at, key, "latest")
            assert balance == words(SUPPLY)
            self.install(asset, code)
            self.rpc.call("anvil_setStorageAt", asset, key, balance)
            self.views([(asset, "decimals", (), 18 if asset == A else 6),
                        (asset, "balanceOf", (self.owner,), SUPPLY)])
            self.approve(asset, pool, MAX)


def run(folder, token_only=False):
    toolchain.activate()
    manifest = json.loads((folder / "manifest.json").read_text())
    config = dict(manifest["parameters"], supply=int(manifest["parameters"]["supply"]), typedBalance=True)
    if not token_only and (config["decimals"], config["supply"]) != (6, SUPPLY):
        raise ValueError("Use --token-only for profiles outside Stable's 6 decimals and 10^24 supply")
    token = dict(abi=json.loads((folder / "abi.json").read_text()), selectors=SELECTORS)
    for kind in ("creation", "runtime"):
        blob = hexfile(folder / (kind + ".hex"))
        assert hashlib.sha256(blob).hexdigest() == manifest["sha256"][kind]
        token[kind] = "0x" + blob.hex()
    with chain.anvil() as rpc:
        check_gas_schedule(rpc)
        creator = rpc.call("eth_accounts")[0]
        check_decoder(rpc, {"from": creator, "gas": hex(8_000_000), "data": token["creation"]})
        normal, invalid = [chain.measure(rpc, token, config, validation_only=b) for b in (False, True)]
        assert normal["deployment"] == invalid["deployment"]
        result = dict(deploy=normal["deployment"]["gas"], token_cases=len(normal["steps"] + invalid["steps"]))
        if token_only:
            return result
        pool = [hexfile(BACKEND / f"stable.{kind}.hex") for kind in ("creation", "runtime")]
        six = [bytes.fromhex(token[k][2:]) for k in ("creation", "runtime")]
        with isolated(rpc):
            reference = Profile(rpc).suite(*pool)
        with isolated(rpc):
            mixed = Mixed(rpc, six).suite(*pool)
        assert mixed == reference, (mixed, reference)
    return dict(result, stable=mixed, decimals=[18, 6, 6])


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions required. Run without -O.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("package", nargs="?", type=Path, default=toolchain.ROOT / ".work/FixedStableB")
    parser.add_argument("--token-only", action="store_true", help="skip Stable and test an issuance of at least 1000 units")
    args = parser.parse_args()
    print(json.dumps(run(args.package, args.token_only), indent=2))
