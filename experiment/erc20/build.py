"""Компиляция обеих реализаций с одной конфигурацией контракта."""
import hashlib
import json
import os
import re
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parent
SOLC = os.environ.get("SOLC", str(Path.home() / ".svm/0.8.34/solc-0.8.34"))
DEFAULT = dict(supply=str(10**24), name="Formal Token", symbol="FMT", decimals=18, typedBalance=True)


def configuration():
    path = ROOT.parent / "generated/erc20.json"
    cfg = json.loads(path.read_text()) if path.exists() else DEFAULT.copy()
    if (cfg.keys() != DEFAULT.keys() or any(type(cfg[k]) is not type(v) for k, v in DEFAULT.items())
            or not cfg["supply"].isascii() or not cfg["supply"].isdecimal()
            or not 0 <= int(cfg["supply"]) < 2**256 or not 0 <= cfg["decimals"] < 256):
        raise ValueError("Ожидалась конфигурация ERC20 с supply в uint256 и decimals в uint8")
    return cfg


def parameters(cfg):
    return f'''// SPDX-License-Identifier: MIT
// Генерируется build.py по параметрам Lean.
pragma solidity 0.8.34;

library Params {{
    string internal constant NAME = hex"{cfg['name'].encode().hex()}";
    string internal constant SYMBOL = hex"{cfg['symbol'].encode().hex()}";
    uint8 internal constant DECIMALS = {cfg['decimals']};
    uint256 internal constant SUPPLY = {int(cfg['supply'])};
}}
'''


def sha256(blob):
    return hashlib.sha256(blob).hexdigest()


def invoke_solc(args):
    response = subprocess.run([SOLC, "--standard-json"], text=True, check=True,
                              input=json.dumps(args), capture_output=True)
    result = json.loads(response.stdout)
    errors = [e["formattedMessage"] for e in result.get("errors", []) if e["severity"] == "error"]
    if errors:
        raise RuntimeError("\n".join(errors))
    return result


def compile_token(contract, cfg, runs=10000, via_ir=True):
    params = parameters(cfg)
    inputs = sorted((ROOT / "vendor").rglob("*.sol")) + [ROOT / f"{contract}.sol"]
    sources = {str(p.relative_to(ROOT)): {"content": p.read_text()} for p in inputs}
    sources["Params.sol"] = {"content": params}
    settings = {
        "optimizer": {"enabled": True, "runs": runs},
        "evmVersion": "cancun", "viaIR": via_ir,
        "metadata": {"appendCBOR": False, "bytecodeHash": "none"},
        "outputSelection": {f"{contract}.sol": {contract: [
            "abi", "evm.methodIdentifiers", "evm.bytecode.object",
            "evm.deployedBytecode.object", "storageLayout"
        ]}}
    }
    args = dict(language="Solidity", sources=sources, settings=settings)
    result = invoke_solc(args)
    token = result["contracts"][f"{contract}.sol"][contract]
    evm = token["evm"]
    layout = token["storageLayout"]["storage"]
    assert [int(e["slot"]) for e in layout[:2]] == [0, 1]
    return dict(abi=token["abi"], selectors=evm["methodIdentifiers"], params=params,
                runtime="0x" + evm["deployedBytecode"]["object"], creation="0x" + evm["bytecode"]["object"],
                settings=settings, layout=layout,
                sources={k: sha256(v["content"].encode()) for k, v in sources.items()})


def save_json(path, data):
    (ROOT / path).write_text(json.dumps(data, indent=2, ensure_ascii=False) + "\n")


def render_text(value):
    raw = value.encode()
    words = ["mstore(0, 32)", f"mstore(32, {len(raw)})"]
    for i in range(0, len(raw), 32):
        words.append(f"mstore({64 + i}, 0x{raw[i:i + 32].hex():0<64})")
    words.append(f"return(0, {64 + (-(-len(raw) // 32) * 32)})")
    return " ".join(words)


def render_yul(cfg, ref, hashes, reuse=False, direct=False):
    selectors = {k.split("(")[0]: "0x" + v for k, v in ref["selectors"].items()}
    assert len(selectors) == 9 and all(int(v, 16) % 256 for v in selectors.values())
    fields = dict(selectors, supply=str(int(cfg["supply"])), precision=str(cfg["decimals"]),
                  encodedName=render_text(cfg["name"]), encodedSymbol=render_text(cfg["symbol"]))
    for key, value in hashes.items():
        fields[key] = value[:10] if key.startswith("ERC20") else value
    fields["onShortBalance"] = (
        f"insufficient({fields['ERC20InsufficientBalance']}, from, funds, amount)"
        if cfg["typedBalance"] else "revert(0, 0)")
    template = (ROOT / "Candidate.yul.in").read_text()
    assert set(re.findall(r"case @(\w+)@", template)) == selectors.keys()
    if reuse:
        # balanceSlot(from) оставил в памяти ноль по смещению 32.
        template = template.replace("let dest := balanceSlot(to)",
                                    "mstore(0, to)\n                        let dest := keccak256(0, 64)")
    if direct:
        # Все ветви завершаются return либо revert, включая вызовы move.
        template = template.replace("switch shr(224, calldataload(0))", "let selector := shr(224, calldataload(0))")
        for key in selectors:
            template = template.replace(f"case @{key}@", f"if eq(selector, @{key}@)")
        template = template.replace("default { revert(0, 0) }", "revert(0, 0)")
    return re.sub(r"@(\w+)@", lambda m: fields[m.group(1)], template)


def compile_yul(ref, source, runs=10000, **details):
    settings = {
        "optimizer": {"enabled": True, "runs": runs, "details": details},
        "evmVersion": "cancun",
        "outputSelection": {"*": {"*": ["evm.bytecode.object", "evm.deployedBytecode.object"]}}
    }
    args = dict(language="Yul", sources={"Candidate.yul": {"content": source}}, settings=settings)
    result = invoke_solc(args)
    evm = result["contracts"]["Candidate.yul"]["FixedToken"]["evm"]
    return dict(abi=ref["abi"], selectors=ref["selectors"], yul=source,
                runtime="0x" + evm["deployedBytecode"]["object"], creation="0x" + evm["bytecode"]["object"],
                settings=settings, sources={"Candidate.yul": sha256(source.encode())})
