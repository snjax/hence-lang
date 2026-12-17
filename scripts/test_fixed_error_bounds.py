"""A failing guard must imply the declared error argument widths on all inputs."""
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import patch

from allowance_fixture import chain, execute, hexfile, word
import fixed_views as compiler

SOURCE = """import FormalEVM.DSL.Fixed.Contract
open FormalEVM DSL.Fixed DSL.Fixed.Concise

contract Narrow (s, msg) {
  state remaining : Nat
  error Nope(address, bool, uint256)
  external set(n : uint256) => do
    require (1 < n) else Nope(n, n, s.remaining)
    update s { remaining = n }
  view last() : uint256 => s.remaining
}
"""


def exercise(rpc, package):
    init, runtime = ("0x" + hexfile(package / f"{k}.hex").hex() for k in ("creation", "runtime"))
    base = {"from": rpc.call("eth_accounts")[1], "gas": hex(500_000)}
    base["to"] = execute(rpc, dict(base, data=init), (True, runtime))["contractAddress"]
    setter = rpc.keccak(b"set(uint256)")[:10]
    getter = rpc.keccak(b"last()")[:10]
    error = rpc.keccak(b"Nope(address,bool,uint256)")[:10]
    state = 0
    for n in (0, 2, 1, 2**256 - 1, 0, 1):
        if n > 1:
            expected = (True, "0x")
            state = n
        else:
            expected = (False, error + word(n) + word(n) + word(state))
        execute(rpc, dict(base, data=setter + word(n)), expected)
        assert rpc.query(dict(base, data=getter)) == (True, "0x" + word(state))


def forged_bool(src, package):
    # Zero is itself canonical, but it is the wrong bytecode when n = 1.
    source = compiler.prelude(src)
    plans = compiler.propose(source, src.stem)
    # Regeneration under the strict profile must never inherit native
    # hashes from a package. Replay workers have frozen imports.
    proposal = compiler.Proposal(src.stem, source, plans)
    with patch.object(compiler.fixed, "_lake", side_effect=AssertionError("nested Lake build")):
        strict = compiler.generate_package("build", src, None, None, SOURCE, mixed_built=True,
                                           proposal=proposal)
    assert "nativeHashes" not in strict["Certificate.lean"]
    assert "nativeHashes" in (package / "Certificate.lean").read_text()
    assert strict["runtime.hex"] == (package / "runtime.hex").read_text()
    plans[2].rows["set"]["errors"]["0"]["args"][1] = ["lit", 0]
    files = compiler.generate_package("build", src, None, "native", SOURCE,
                                     proposal=compiler.Proposal(src.stem, source, plans))
    assert files["runtime.hex"] != (package / "runtime.hex").read_text()
    try:
        compiler.replay(files, "native")
    except SystemExit as exc:
        if "cannot verify ABI byte payload" not in str(exc):
            raise
    else:
        raise AssertionError("accepted a forged boolean reply")


def check(tmp):
    src = tmp / "Narrow.lean"
    src.write_text(SOURCE)
    package = tmp / "package"
    compiler.run("build", src, package, "native")
    with chain.anvil() as rpc:
        exercise(rpc, package)
    forged_bool(src, package)
    for kind, modified in [
        ("bool", SOURCE.replace("1 < n", "2 < n")),
        ("address", SOURCE.replace("Nope(n, n,", "Nope(s.remaining, n,")),
    ]:
        src.write_text(modified)
        try:
            compiler.run("build", src, tmp / kind, "native")
        except SystemExit as exc:
            if "cannot prove canonical ABI arguments" not in str(exc) or "Nope" not in str(exc):
                raise
        else:
            raise AssertionError(f"accepted a potentially out-of-range {kind} in Nope")
        assert not (tmp / kind / "runtime.hex").exists()
    print("Checked guard-dependent typed error bounds on Cancun and rejected unsafe bool and address")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("assertions must be enabled")
    with TemporaryDirectory() as folder:
        check(Path(folder))
