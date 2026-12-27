"""Pinned Linux x86-64 tools. Run directly to install under .work/bench."""
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
BIN = ROOT / ".work/bench"
# (release, binary digest, URL, optionally tar member and archive digest)
TOOLS = {
    "solc": (
        "0.9.0+e1c1dafd", "6e88607e4b42b2bf5094d2e4722c2b0f00da68221887f2a65ceaec6e68e1e08c",
        "https://binaries.soliditylang.org/linux-amd64/solc-linux-amd64-v0.9.0+commit.e1c1dafd"),
    "solar": (
        "0.3.1+a849fe3d", "2cee622cbe8ee4a50c0c851b81654cd5edf9481685c2149aca8840313e341871",
        "https://github.com/paradigmxyz/solar/releases/download/v0.3.1/solar-x86_64-unknown-linux-gnu.tar.gz",
        "solar-x86_64-unknown-linux-gnu/solar",
        "0a620c9da5918c773a8630a8a25da83ee2b6101dcf53b7eea304af96b41e8b4a"),
    "lithe": (
        "0.7.0+ce0b12f7", "2acc748887d2bbf577409fcc2bbc5237180cf3189fe0bb27cf2f1088b410ec1e",
        "https://github.com/celestiaorg/lithe/releases/download/v0.7.0/lithe-x86_64-unknown-linux-musl"),
    "anvil": (
        "1.4.4+05794498", "05ee0cf1758024ea5e23dae562d92955ace205ab299091a43d2fa5bdeb6933bd",
        "https://github.com/foundry-rs/foundry/releases/download/v1.4.4/foundry_v1.4.4_linux_amd64.tar.gz",
        "anvil", "22ba110a40e4de7791b007b08284e7b038c6bd4ce141b7ac34b5accec04f71a4"),
    # For the commands on docs/after-verified.md. No comparison uses it.
    "cast": (
        "1.4.4+05794498", "d55f540256f0dd8b940a125d435919948a5e8c140262e9923067cbfa95ef2970",
        "https://github.com/foundry-rs/foundry/releases/download/v1.4.4/foundry_v1.4.4_linux_amd64.tar.gz",
        "cast", "22ba110a40e4de7791b007b08284e7b038c6bd4ce141b7ac34b5accec04f71a4"),
}


def verify(path, digest):
    if not path.is_file() or hashlib.sha256(path.read_bytes()).hexdigest() != digest:
        raise RuntimeError(f"Missing file or incorrect SHA256 for {path}. Run python3 bench/toolchain.py")


def install(names=None):
    BIN.mkdir(parents=True, exist_ok=True)
    for name in TOOLS if names is None else names:
        version, digest, url, *archive = TOOLS[name]
        print(name, version, flush=True)
        target = BIN / name
        if target.exists():
            verify(target, digest)
            continue
        with tempfile.TemporaryDirectory(dir=BIN) as work:
            binary = Path(work) / name
            download = Path(work) / "release.tar.gz" if archive else binary
            subprocess.run(["curl", "-fsSL", "--retry", "3", url, "-o", download], check=True)
            if archive:
                member, checksum = archive
                verify(download, checksum)
                with binary.open("wb") as out:
                    subprocess.run(["tar", "-xzOf", download, member], stdout=out, check=True)
            verify(binary, digest)
            binary.chmod(0o755)
            binary.replace(target)


def activate(names=None):
    """Verify the requested tools before use. Full comparisons require every tool but cast by default."""
    selected = {name: TOOLS[name] for name in ([x for x in TOOLS if x != "cast"] if names is None else names)}
    for name, (_, digest, *_) in selected.items():
        verify(BIN / name, digest)
    os.environ["PATH"] = str(BIN) + os.pathsep + os.environ["PATH"]
    os.environ["LITHE_CACHE_DIR"] = ""
    return {name: v[0] for name, v in selected.items()}


def compile_json(compiler, name, settings, directory=HERE, *, check_abi=None, contract=None):
    lithe = compiler == "lithe"
    source = name + (".lithe" if lithe else ".sol")
    payload = {
        "language": "Lithe" if lithe else "Solidity",
        "sources": {source: {"content": (directory / source).read_text()}},
        "settings": settings,
    }
    result = subprocess.run([BIN / compiler, "--standard-json"], input=json.dumps(payload),
                            text=True, stdout=subprocess.PIPE, check=True)
    output = json.loads(result.stdout)
    errors = [x for x in output.get("errors", []) if x["severity"] == "error"]
    if errors:
        raise ValueError(errors)
    contract = output["contracts"][source][contract or name]
    if check_abi is not None:
        check_abi(contract["abi"])
    evm = contract["evm"]
    return evm["bytecode"]["object"], evm["deployedBytecode"]["object"], evm["methodIdentifiers"]


def builds(name, directory=HERE, *, check_abi=None):
    for runs in [1, 200, 10_000, 1_000_000]:
        for via in [True, False]:
            settings = {
                "evmVersion": "cancun", "viaIR": via,
                "metadata": {"appendCBOR": False, "bytecodeHash": "none"},
                "optimizer": {"enabled": True, "runs": runs},
                "outputSelection": {"*": {"*": [
                    "evm.bytecode.object", "evm.deployedBytecode.object", "evm.methodIdentifiers"]}},
            }
            if check_abi is not None:
                settings["outputSelection"]["*"]["*"].append("abi")
            label = "viaIR" if via else "legacy"
            yield f"solc/{label}/{runs}", compile_json("solc", name, settings, directory, check_abi=check_abi)
        for goal in ["gas", "size"]:
            path = f"{name}.sol"
            emit = "bin,bin-runtime,hashes" + (",abi" if check_abi is not None else "")
            cmd = [BIN / "solar", "--evm-version", "cancun", "-O", goal, "--optimize-runs", str(runs),
                   "-j", "2", "--emit", emit, path]
            result = subprocess.run(cmd, cwd=directory, text=True, capture_output=True)
            if result.returncode:
                raise ValueError(result.stderr)
            obj = json.loads(result.stdout)["contracts"][path + ":" + name]
            if check_abi is not None:
                check_abi(obj["abi"])
            yield f"solar/{goal}/{runs}", (obj["bin"], obj["bin-runtime"], obj["hashes"])
    yield "lithe/prague", compile_json("lithe", name, {
        "evmVersion": "prague", "compilationTarget": {f"{name}.lithe": name}}, directory, check_abi=check_abi)


if __name__ == "__main__":
    import argparse

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--only", choices=TOOLS, action="append")
    install(parser.parse_args().only)
