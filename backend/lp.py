"""Propose a V1 exchange LP component and its local proof scripts."""
from pathlib import Path
import argparse
import json
import sys

from generate import Image, dispatch, TRANSFER, APPROVAL, lean_module
ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
from inventory_boot import creation
from segments import render


def runtime():
    table, entries = dispatch()
    image = Image()
    emit = image.emit

    def method(name):
        row = entries[name]
        emit(f"ALIGN2 {name}: DEST {row['selector']} XOR VALUE OR")
        if row["size"] > 4:
            emit(f"{row['size']} SIZE LT OR")
        emit(f"@reject JUMPI {name}.body:")

    emit("0 LOAD 224 SHR TABLE DUP2 27 SHR BYTE 1 SHL JUMP")
    emit("ALIGN2 reject: DEST 0 0 REVERT")
    emit("reply: DEST 0 STORE 32 0 halt: RETURN")
    method("name")
    emit("0x556e6973776170205631 176 SHL @reply JUMP endName:")
    method("symbol")
    emit("0x554e492d5631 208 SHL @reply JUMP endSymbol:")
    method("decimals")
    emit("18 @reply JUMP endDecimals:")
    ledger(emit, method)
    return image.link(table), image.labels


def ledger(emit, method, *, before_approval="", before_spend="", after_limit=""):
    """Shared storage convention and method bodies for an embedded LP ledger."""
    method("totalSupply")
    emit("1 total: SLOAD totalRead: @reply JUMP endTotal:")
    method("balanceOf")
    clean = "DUP1 160 SHR @reject JUMPI"
    emit(f"4 LOAD {clean} owner: 2 ADD balance: SLOAD balanceRead: @reply JUMP endBalance:")
    method("allowance")
    # Balances are direct keys in [2,2^160+1]. Set a higher bit to
    # keep the entire allowance region disjoint for every possible hash.
    key = "64 0 KECCAK 1 161 SHL OR"
    emit(f"4 LOAD 36 LOAD DUP2 OR 160 SHR @reject JUMPI pair:")
    # Reload the two words after validating both at once.
    emit(f"0 STORE 36 LOAD 32 STORE {key} limit: SLOAD limitRead: @reply JUMP endLimit:")
    method("approve")
    emit(f"4 LOAD {clean} spender: CALLER DUP1 0 STORE DUP2 32 STORE")
    emit(f"36 LOAD DUP1 {key} {before_approval} approveWrite: SSTORE approval: 0 STORE {APPROVAL} @log JUMP endApproval:")
    method("transferFrom")
    emit("1 36 LOAD 4 LOAD DUP2 DUP2 OR 160 SHR @reject JUMPI fromPair: 68 LOAD @move JUMP endFrom:")
    method("transfer")
    emit(f"0 4 LOAD {clean} receiver: CALLER 36 LOAD")
    emit("move: DEST DUP2 2 ADD DUP1 funds: SLOAD funded: DUP3 DUP2 LT @reject JUMPI")
    emit("debit: DUP3 SWAP1 SUB SWAP1 debitWrite: SSTORE")
    emit("credit: DUP3 2 ADD DUP1 current: SLOAD loaded: DUP3 ADD SWAP1 creditWrite: SSTORE")
    emit("branch: SWAP3 @spend JUMPI")
    emit(f"sent: DEST SWAP2 0 STORE SWAP1 {TRANSFER}")
    emit("log: DEST 32 0 LOG3 1 0 STORE 32 0 logHalt: RETURN")
    emit(f"spend: DEST {before_spend} DUP1 0 STORE CALLER 32 STORE {key} DUP1 ceiling: SLOAD")
    emit(f"{after_limit} allowed: DUP5 DUP2 LT @reject JUMPI deduct: DUP5 SWAP1 SUB SWAP1")
    emit("spendWrite: SSTORE spent: @sent JUMP endSpend:")


def binding(namespace, labels, *, shared=False):
    """Instantiate reusable ledger proofs at the linked program counters."""
    schema = "Shared" if shared else "Fragment"
    lines = ["import FormalEVM.LP.Fragment", f"import {namespace}.Segments", "",
             f"namespace {namespace}", "open FormalEVM", "set_option maxRecDepth 48000",
             "set_option maxHeartbeats 4000000", "", f"def fragment : LP.{schema} code where"]
    lines.extend(binding_fields(labels, shared=shared))
    return "\n".join(lines + ["", f"end {namespace}", ""])


def binding_fields(labels, *, shared=False, decision="decide +kernel"):
    """Generate the PC map and its checked local obligations for a linked image."""
    lines = []
    rename = {"totalSupply.body": "supply", "move": "movePC", "limit": "limitPC"}
    for key in ("reject reply totalSupply.body total owner balance pair limit spender approveWrite "
                "fromPair receiver move funds debit debitWrite current creditWrite sent log spend "
                "ceiling deduct spendWrite").split():
        lines.append(f"  {rename.get(key, key)} := {labels[key]}")
    lines.append(f"  approvalData := {labels['approval']+3}")
    lines.append(f"  transferData := {labels['sent']+6}")
    for field in ("rejectValid emitValid replyDest replyValid approvalTopic transferTopic "
                  "totalOp balanceOp limitOp fundsOp currentOp ceilingOp approveWriteOp "
                  "debitWriteOp creditWriteOp spendWriteOp").split():
        lines.append(f"  {field} := by {decision}")
    for field in ("getTotal sendTotal getBalance sendBalance getLimit sendLimit setLimit approved "
                  "fromArgs sendArgs getFunds enough subtract getCurrent increase delegated paid "
                  "paidFrom getCeiling permitted decrease deducted").split():
        if not shared or field not in ("setLimit", "getCeiling", "permitted", "decrease", "deducted"):
            lines.append(f"  {field} := Paths.{field}")
    return lines


def artifacts():
    rt, labels = runtime()
    init = creation({"slots": [], "initial": []}, {}, rt)
    yield "backend/lp.runtime.hex", rt.hex() + "\n"
    yield "backend/lp.creation.hex", init.hex() + "\n"
    yield "backend/lp.json", json.dumps(labels, indent=2) + "\n"
    yield "FormalEVM/LP/Code.lean", lean_module("LP", rt, init, labels["reject"])

    yield "FormalEVM/LP/Binding.lean", binding("FormalEVM.LP", labels)
    def path(name, start, end, stack="", memory=()):
        return name, labels[start], labels[end], stack, memory

    fragments = [
        path("readName", "name.body", "endName"),
        path("readSymbol", "symbol.body", "endSymbol"),
        path("readDecimals", "decimals.body", "endDecimals"),
    ] + ledger_paths(labels)
    yield "FormalEVM/LP/Segments.lean", render(
        "FormalEVM.LP.Paths", fragments, code=rt,
        imports=["FormalEVM.LP.Code", "FormalEVM.Proof.Blocks"])


def ledger_paths(labels, *, guarded=False):
    def path(name, start, end, stack="", memory=()):
        return name, labels[start], labels[end], stack, memory

    return [
        path("getTotal", "totalSupply.body", "total"),
        path("sendTotal", "totalRead", "endTotal", "v"),
        path("checkBalance", "balanceOf.body", "owner"),
        path("getBalance", "owner", "balance", "a"),
        path("sendBalance", "balanceRead", "endBalance", "v"),
        path("checkPair", "allowance.body", "pair"),
        path("getLimit", "pair", "limit", "a"),
        path("sendLimit", "limitRead", "endLimit", "v", ["x","y"]),
        path("checkSpender", "approve.body", "spender"),
        path("setLimit", "spender", "readOld" if guarded else "approveWrite", "a"),
        path("approved", "approval", "endApproval", "n a b", ["x","y"]),
        path("checkFrom", "transferFrom.body", "fromPair"),
        path("fromArgs", "fromPair", "endFrom", "a b 1"),
        path("checkReceiver", "transfer.body", "receiver"),
        path("sendArgs", "receiver", "move", "b 0"),
        path("getFunds", "move", "funds", "n a b f"),
        path("enough", "funded", "debit", "v k n a b f"),
        path("subtract", "debit", "debitWrite", "v k n a b f"),
        path("getCurrent", "credit", "current", "n a b f"),
        path("increase", "loaded", "creditWrite", "v k n a b f"),
        path("delegated", "branch", "sent", "n a b f"),
        path("paid", "sent", "log", "a b n"),
        path("paidFrom", "sent", "log", "a b n", ["x","y"]),
        path("getCeiling", "checkLimit" if guarded else "spend", "ceiling", "a b n"),
        path("permitted", "allowed", "deduct", "v k a b n", ["x","y"]),
        path("decrease", "deduct", "spendWrite", "v k a b n", ["x","y"]),
        path("deducted", "spent", "endSpend", "a b n", ["x","y"]),
    ]


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    for name, data in artifacts():
        target = ROOT / name
        if parser.parse_args().check:
            if target.read_text() != data:
                raise SystemExit("Stale file " + name)
        else:
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_text(data)
