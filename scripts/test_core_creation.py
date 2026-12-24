"""Creations with any bytes behind the creation code. The theorem speaks about all of them.

    python3 -B scripts/test_core_creation.py

If the bytes do not encode arguments of the right types, the creation has to fail. So a package whose
constructor lacks one of its checks must not verify, although it does the right thing for every encoding
that a compiler would write. On Anvil the packages that verify refuse the malformed creations, and accept
those that only look unusual: surplus bytes, and a string that stands somewhere else.
"""
from functools import partial
import json
from pathlib import Path
import shutil
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT / "untrusted"), str(ROOT)]
from backend.core import chain
from backend.core.evm import selector
from core_suite import DRIVER, FAST, accept, need, parallel, read_hex, reject, write_image

SENDER = 0xa11ce001
FEED = 0xfeed
TEXT = b"a title"


def words(*values):
    return b"".join(n.to_bytes(32) for n in values)


def string(at, text=TEXT, length=None):
    """The head names the place AT. The string stands there, behind zeros."""
    return words(at).ljust(at, b"\0") + words(len(text) if length is None else length) + text.ljust((len(text) + 31) // 32 * 32, b"\0")


def feed(node, a, hints):
    slot, = hints["layout"]["entries"][hints["places"]["feed"]["entry"]]["scalar"]
    return int(node.rpc("eth_getStorageAt", chain.address(a), hex(slot), "latest"), 16)


def title(node, a, _):
    said = bytes.fromhex(node.rpc("eth_call", {"to": chain.address(a), "data": f"0x{selector('get()'):08x}"}, "latest")[2:])
    return said[64:64 + int.from_bytes(said[32:64])]


# For each source: how to read what the constructor stored, creations with this value, malformed ones, and
# checks of the constructor that an altered image lacks. END is the least size of a creation code with
# arguments, SIZE the size without them. Caption does not need the check of the least size: its only argument
# is a string, and a string that lies inside of the bytes takes 32 of them. An image without it verifies.
CASES = {
    "examples/core/external/OpenShop.hence": (
        feed, FEED,
        {"the usual argument": words(FEED), "surplus bytes": words(FEED) + b"\xff" * 45},
        {"no argument": b"", "one byte too few": words(FEED)[:-1], "more than an address": words(2**160 + FEED)},
        # PUSH2 END, CODESIZE, LT and PUSH1 160, SHR.
        {"any length": lambda end, size: (b"\x61" + end + b"\x38\x10", b"\x61\0\0\x38\x10"),
         "any word as an address": lambda end, size: (b"\x60\xa0\x1c", b"\x60\xff\x1c")}),
    "tests/core/small/Caption.hence": (
        title, TEXT,
        {"the usual argument": string(32), "surplus bytes": string(32) + b"\xff" * 45, "a string somewhere else": string(101),
         "a string without the zeros at its end": string(32)[:64 + len(TEXT)]},
        {"no argument": b"", "one byte too few": words(32)[:-1], "no string": words(32), "a string that ends behind the last byte": string(32, length=33),
         "a string that begins behind the last byte": words(4096), "a string at 2^64": words(2**64, 7) + TEXT,
         "a string at 2^256 - 32": words(2**256 - 32, 7) + TEXT, "a string that is too long for its type": string(32, b"x" * 41)},
        # PUSH1 64, SHR. PUSH2 SIZE, CODESIZE, SUB. PUSH1 40, DUP3, GT.
        {"a string far behind the last byte": lambda end, size: (b"\x60\x40\x1c", b"\x60\xff\x1c"),
         "a string that ends behind the last byte": lambda end, size: (b"\x61" + size + b"\x38\x03", b"\x61\0\0\x38\x03"),
         "a string that is too long for its type": lambda end, size: (b"\x60\x28\x82\x11", b"\x60\x29\x82\x11")}),
    "tests/core/small/Titles.hence": (
        lambda node, a, _: node.rpc("eth_call", {"to": chain.address(a), "data": f"0x{selector('both()'):08x}"}, "latest"),
        "0x" + (words(64, 128, len(TEXT)) + TEXT.ljust(32, b"\0") + words(0)).hex(),
        {"the usual arguments": words(64, 128, len(TEXT)) + TEXT.ljust(32, b"\0") + words(0),
         "the strings in the other order": words(96, 64, 0, len(TEXT)) + TEXT},
        {"no argument": b"", "32 zeros, which would be two empty strings at 0": words(0)},
        {"any length": lambda end, size: (b"\x61" + end + b"\x38\x10", b"\x61\0\0\x38\x10")}),
}


def arguments(package):
    """How many the constructor takes. Here each of them has one word in the head."""
    row, = (x for x in json.loads((package / "abi.json").read_text()) if x["type"] == "constructor")
    return len(row["inputs"])


def altered(package, folder, change, count):
    """The same package without one check of the constructor."""
    shutil.copytree(package, folder)
    creation, runtime = (read_hex(package / f"{k}.hex") for k in ("creation", "runtime"))
    start, size = json.loads((package / "hints.json").read_text())["creation"]["runtimeOffset"], len(creation)
    old, new = change((size + 32 * count).to_bytes(2), size.to_bytes(2))
    need(creation[:start].count(old) == 1 and len(old) == len(new), f"{folder.name}: the constructor does not have this check exactly once")
    write_image(folder, creation=creation[:start].replace(old, new) + creation[start:], runtime=runtime)


def create(node, creation, data):
    """The address of the new contract, or None."""
    tx = {"from": chain.address(SENDER), "data": "0x" + (creation + data).hex(), "gas": hex(5_000_000), "gasPrice": "0x0"}
    got = node.receipt(node.rpc("eth_sendTransaction", tx))
    return int(got["contractAddress"], 16) if int(got["status"], 16) == 1 else None


def main():
    (ROOT / ".work").mkdir(exist_ok=True)
    with TemporaryDirectory(dir=ROOT / ".work", prefix="creation-") as tmp:
        tasks, made = [], 0
        for k, (name, (read, value, good, bad, checks)) in enumerate(CASES.items()):
            package = Path(tmp) / f"good{k}"
            accept(DRIVER, "build", ROOT / name, package)
            creation, hints = read_hex(package / "creation.hex"), json.loads((package / "hints.json").read_text())
            with chain.anvil() as node:
                node.many([("anvil_setBalance", chain.address(SENDER), hex(10**20)), ("anvil_impersonateAccount", chain.address(SENDER))])
                for what, data in good.items():
                    a = create(node, creation, data)
                    need(a is not None and read(node, a, hints) == value, f"{name}: a creation with {what} does not store its argument")
                for what, data in bad.items():
                    need(create(node, creation, data) is None, f"{name}: a creation with {what} succeeds")
            made += len(good) + len(bad)
            for j, (what, change) in enumerate(checks.items()):
                folder = Path(tmp) / f"bad{k}-{j}"
                altered(package, folder, change, arguments(package))
                tasks.append(partial(reject, DRIVER, f"{Path(name).stem} takes {what}", "verify", ROOT / name, folder, *FAST,
                                     reasons={"condition"}, methods=["constructor"]))
        parallel(tasks, 2)
    print(f"creation: {len(CASES)} packages verified, {made} creations as specified, {len(tasks)} images without a check rejected")


if __name__ == "__main__":
    main()
