"""Link a two-pool registry. Run Lean on the emitted file to check the literal bytes."""
import argparse
from pathlib import Path

SELECTORS = {"getExchange": 0x06F2BF62, "setup": 0x66D38203}


def integer(n):
    if isinstance(n, str):
        return int(n, 16 if n.lower().startswith("0x") else 10)
    if type(n) is not int:
        raise TypeError("expected an integer or an address string")
    return n


def factory(selectors, tokens, pools):
    """Interface for bench/v1_market.py. All links occupy a full PUSH20."""
    if any(integer(selectors[k]) != v for k, v in SELECTORS.items()):
        raise ValueError("unexpected registry ABI selector")
    a, b = map(integer, tokens)
    x, y = map(integer, pools)
    if len({a, b, x, y}) != 4 or not all(10 < v < 1 << 160 for v in (a, b, x, y)):
        raise ValueError("expected four distinct nonzero ordinary Cancun addresses")
    rt = b"".join([
        # Check address width, minimum calldata length and call value.
        bytes.fromhex("6004358060a01c6024361017341760a3578073"),
        a.to_bytes(20, "big"), bytes.fromhex("1473"), x.to_bytes(20, "big"),
        bytes.fromhex("029073"),
        b.to_bytes(20, "big"), bytes.fromhex("1473"), y.to_bytes(20, "big"),
        # getExchange returns the mapped address, including zero on a miss.
        bytes.fromhex("02175f3560e01c806306f2bf6214609b57"),
        # setup forwards the first 36 bytes only, to a registered market.
        bytes.fromhex("6366d382031881151760a35760245f5f3760205f60245f5f855af11560a35700"),
        bytes.fromhex("5b505f5260205ff35b5f5ffd"),
    ])
    return bytes.fromhex("34600d5760a78060115f395ff35b5f5ffd") + rt, rt


def emit(path, tokens, pools):
    init, rt = factory(SELECTORS, tokens, pools)
    path.mkdir(exist_ok=True, parents=True)
    (path / "runtime.hex").write_text(rt.hex() + "\n")
    (path / "creation.hex").write_text(init.hex() + "\n")
    links = ",".join(str(integer(v)) for v in (*tokens, *pools))
    (path / "RegistryProof.lean").write_text(f"""import FormalEVM.Registry.Certified

namespace FormalEVM.Registry.Linked
set_option maxRecDepth 10000
def links : Config := ⟨{links}⟩
def init : EVM.Bytes := {list(init)}
def runtime : EVM.Bytes := {list(rt)}
theorem certified : Certified links init runtime :=
  certify (by decide +kernel) rfl rfl
end FormalEVM.Registry.Linked
""")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("out", type=Path)
    parser.add_argument("tokens", nargs=2)
    parser.add_argument("pools", nargs=2)
    args = parser.parse_args()
    emit(args.out, args.tokens, args.pools)
