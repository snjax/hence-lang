"""Regenerate a source-only account book, mutate the input and run its exact deployment on Cancun."""
import argparse
import json
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "examples/fixed/Token.hence"
MAX = 2**256 - 1


def cli(command, source, folder, *, reject=None):
    args = [sys.executable, "-B", "scripts/hence_alpha.py", command, str(source), str(folder), "--trust", "native"]
    result = subprocess.run(args, cwd=ROOT, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    if reject is not None:
        assert result.returncode and reject in result.stdout, result.stdout
        print(f"Rejected {reject}", flush=True)
    elif result.returncode:
        raise RuntimeError(result.stdout)
    else:
        print(result.stdout, end="", flush=True)
        return result.stdout


def check_chain(package, transfer="transfer", *, unlimited=True, typed=False, balance_first=False, after_move=False):
    from allowance_fixture import chain, create, encode, hexfile, signature, word
    from backend.generate import Image

    abi = json.loads((package / "abi.json").read_bytes())
    with chain.anvil() as rpc:
        assert rpc.call("anvil_nodeInfo")["hardFork"] == "Cancun"
        owner, spender, other = rpc.call("eth_accounts")[:3]
        tags = {e["name"]: rpc.keccak(signature(e).encode()) for e in abi if "name" in e}
        errors = {"InsufficientAllowance", "InsufficientBalance"} if typed else set()
        assert set(tags) == errors | {"totalSupply", "balanceOf", "allowance", transfer, "approve",
                                      "transferFrom", "Transfer", "Approval"}
        runtime = hexfile(package / "runtime.hex")
        init = hexfile(package / "creation.hex") + bytes.fromhex(word(100))
        dst = create(rpc, owner, runtime, init)

        # A top-level eth_call can write. Execute a real child STATICCALL and
        # return its status, return length and all four words of result space.
        probe = Image()
        for offset in range(0, 128, 32):
            probe.emit(f"{offset} LOAD {offset} STORE")
        probe.emit(f"GAS 256 STORE 128 128 SIZE 0 {dst} 200000 STATICCALL "
                   "GAS 96 STORE 0 STORE RETURNDATASIZE 32 STORE 256 MLOAD 64 STORE 256 0 RETURN")
        proxy = create(rpc, owner, probe.link())

        def static(name, args, *, value=None, error=None, suffix="", malformed=False):
            data = tags[name][:10] + encode(args) + suffix
            tx = {"from": owner, "to": proxy, "gas": hex(500_000), "data": data}
            ok, blob = rpc.query(tx)
            assert ok
            result = bytes.fromhex(blob[2:])
            assert int.from_bytes(result[:32]) == int(value is not None)
            n = int.from_bytes(result[32:64])
            expected = word(value) if value is not None else ""
            if error and typed and not after_move:
                expected = tags[error[0]][2:10] + encode(error[1:])
            assert n <= 128 and result[128:128+n].hex() == expected, (name, args, blob, expected)
            # An exception consumes the entire child budget. Empty REVERT,
            # typed rejection and read-only success all return unused gas.
            spent = int.from_bytes(result[64:96]) - int.from_bytes(result[96:128])
            fault = value is None and not expected and not malformed
            assert (spent >= 200_000 if fault else spent < 30_000), (name, args, spent, fault)

        static("totalSupply", [], value=100)
        static(transfer, [owner, 0])
        static(transfer, [2**160, 1], malformed=True)
        static(transfer, [owner], malformed=True)
        static("transferFrom", [owner, other, 0])
        static(transfer, [other, 1], error=("InsufficientBalance", proxy, 0, 1), suffix="abcd")
        static("transferFrom", [owner, other, 101],
               error=("InsufficientBalance", owner, 100, 101) if balance_first
               else ("InsufficientAllowance", proxy, 0, 101))

        if not typed:
            # Stress rollback with a pre-existing nonzero transient slot in
            # the caller's storage context. DELEGATECALL here is a test rig,
            # outside the certified direct-entry idle-slot premise.
            delegate = Image()
            delegate.emit("0x1234 0 TSTORE")
            for offset in range(0, 128, 32):
                delegate.emit(f"{offset} LOAD {offset} STORE")
            delegate.emit(f"GAS 128 STORE 0 0 SIZE 0 {dst} 200000")
            delegate.source.append(b"\xf4")  # DELEGATECALL
            delegate.emit("GAS 96 STORE 0 STORE 0 TLOAD 32 STORE 128 MLOAD 64 STORE 128 0 RETURN")
            caller = create(rpc, owner, delegate.link())
            for name, args in ((transfer, [other, 1]), ("transferFrom", [owner, other, 1])):
                tx = {"from": owner, "to": caller, "gas": hex(500_000), "data": tags[name][:10] + encode(args)}
                ok, blob = rpc.query(tx)
                assert ok
                status, slot, before, after = [int(blob[i:i+64], 16) for i in range(2, len(blob), 64)]
                assert status == 0 and slot == 0x1234 and before - after < 30_000, (name, blob)

        def call(name, actor, args=(), expected=1, *, log=None, suffix="", error=None):
            data = tags[name][:10] + encode(args) + suffix
            tx = {"from": actor, "to": dst, "gas": hex(500_000), "data": data}
            actual = rpc.query(tx)
            if expected is None:
                data = "0x" if not typed else tags[error[0]][:10] + encode(error[1:])
                assert actual == (False, data), (name, actual, data)
                receipt = rpc.send(tx)
                assert receipt["status"] == "0x0" and not receipt["logs"]
                return
            assert actual == (True, "0x" + word(expected)), (name, actual)
            if log is not None:
                kind, src, target, amount = log
                receipt = rpc.send(tx)
                assert receipt["status"] == "0x1"
                event, = receipt["logs"]
                assert event["topics"] == [tags[kind], "0x" + word(src), "0x" + word(target)]
                assert event["address"].lower() == dst and event["data"] == "0x" + word(amount)

        call("approve", owner, [proxy, 101], log=("Approval", owner, proxy, 101))
        static("transferFrom", [owner, other, 101], error=("InsufficientBalance", owner, 100, 101))
        static("transferFrom", [owner, owner, 100])
        static("allowance", [owner, proxy], value=101)
        static("balanceOf", [owner], value=100)
        for bad in ("0x", "0x00", "0xffffffff", tags[transfer][:10] + word(0),
                    tags["balanceOf"][:10] + word(2**160)):
            assert rpc.query({"from": owner, "to": dst, "data": bad}) == (False, "0x")
        call("totalSupply", spender, expected=100)
        call("balanceOf", other, [owner], 100)
        call(transfer, owner, [owner, 100], log=("Transfer", owner, owner, 100))
        call(transfer, owner, [owner, 101], None, error=("InsufficientBalance", owner, 100, 101))
        call(transfer, spender, [owner, 0], log=("Transfer", spender, owner, 0))
        call(transfer, owner, [other, 5], log=("Transfer", owner, other, 5), suffix="ff0011")
        call("balanceOf", spender, [owner], 95)
        call("transferFrom", spender, [owner, other, 0], log=("Transfer", owner, other, 0))
        call("approve", owner, [spender, 10], log=("Approval", owner, spender, 10))
        # Both conditions fail. The first source check determines the payload.
        call("transferFrom", spender, [owner, other, 101], None,
             error=("InsufficientBalance", owner, 95, 101) if balance_first
             else ("InsufficientAllowance", spender, 10, 101))
        call("transferFrom", spender, [owner, other, 11], None,
             error=("InsufficientAllowance", spender, 10, 11))
        call("allowance", other, [owner, spender], 10)
        call("allowance", other, [spender, owner], 0)
        call("transferFrom", spender, [owner, owner, 7], log=("Transfer", owner, owner, 7))
        call("allowance", owner, [owner, spender], 3)
        call("balanceOf", spender, [owner], 95)
        call("approve", owner, [spender, MAX], log=("Approval", owner, spender, MAX))
        call("transferFrom", spender, [owner, other, 96], None,
             error=("InsufficientBalance", owner, 95, 96))
        call("transferFrom", spender, [owner, other, 95], log=("Transfer", owner, other, 95))
        call("allowance", other, [owner, spender], MAX if unlimited else MAX - 95)
        call("balanceOf", spender, [owner], 0)
        call("balanceOf", owner, [other], 100)
        call("totalSupply", owner, expected=100)
    print("Cancun deployment, ABI, STATICCALL, aliases, self-transfers, logs, debit failures and allowances passed", flush=True)


def with_errors(text, *, balance_first=False, after_move=False):
    declarations = ("  error InsufficientBalance(address, UInt, UInt)\n"
                    "  error InsufficientAllowance(address, UInt, UInt)\n")
    balance = ("    require amount <= src.balance else "
               "InsufficientBalance(src, src.balance, amount)\n")
    permission = ("    require amount <= limit(owner, spender) else "
                  "InsufficientAllowance(spender, limit(owner, spender), amount)\n")
    if after_move:
        funds = balance.replace("src", "owner")
        checks = funds + permission if balance_first else permission + funds
        return (text.replace("  constructor(", declarations + "  constructor(")
                    .replace("    emit Transfer(sender", balance.replace("src", "sender") + "    emit Transfer(sender")
                    .replace("    if limit(", checks + "    if limit("))
    if balance_first:
        text = text.replace("    move(sender, to, amount)",
                            balance.replace("src", "sender") + "    move(sender, to, amount)")
        permission = balance.replace("src", "owner") + permission
        balance = ""
    return (text.replace("  constructor(", declarations + "  constructor(")
                .replace("    src.balance -=", balance + "    src.balance -=")
                .replace("    move(owner, to, amount)", permission + "    move(owner, to, amount)"))


def check_static_barrier(src):
    """Replay two real bodies against one parsed source. Only the right barrier may pass."""
    import fixed_views as compiler

    ns = compiler.fixed_source.NAMESPACE
    source = compiler.fixed_source.declarations(src)
    plan, getters, updates, methods, *_ = compiler.propose(compiler._prelude(ns, source), ns)

    def propose(idx):
        out = compiler.fixed_update_image.compile_runtime(updates, getters=getters, methods=methods,
                                                           order=list(methods), guarded=True, creation_plan=plan)
        return compiler.lift.guarded_reason(out.code, out.body_pc[idx], delayed=True)

    # The pair path also exercises an explicit typed allowance comparison
    # followed by a checked finite debit, including its sub = none branch.
    for name, guards in (("transfer", 1), ("transferFrom", 2)):
        idx = list(methods).index(name)
        row = updates.rows[name]
        assert row["probe"] == guards
        valid = propose(idx)
        row["probe"] = guards - 1
        invalid = propose(idx)
        row["probe"] = guards
        check_lifted_barrier(source, idx, valid, invalid, table="pairBase" in row)
        print(f"Rejected premature STATICCALL barrier in lifted {name}", flush=True)


def check_lifted_barrier(source, idx, valid, invalid, *additional, table=False):
    """Run the Lean body replay even on a candidate rejected by the linker."""
    import fixed_views as compiler

    ns = compiler.fixed_source.NAMESPACE
    mutations = (invalid, *additional)
    assert len(set((valid, *mutations))) == 1 + len(mutations)
    prop = f"obligations (PairWrites.DeferredBody {str(table).lower()} ({ns}.barrier {ns}.model) events slots pairBase) (pick {ns}.methods [{idx}])"
    replay = (f"replay_pair_updates slots with events using [scalarSlots, accountBase, pairBase, {ns}.barrier, "
              f"{ns}.Row.barrier, {ns}.model, List.find?, List.take] errors pairErrors nativeHashes")
    req = ("import Hence.IR.Auto.Batch.PairWrites\nimport Hence.IR.Auto.Batch.PairLayout\n"
           + source + compiler.declarations(ns, address=True, pairs=True) + f"""
namespace Hence.FixedRequest
open EVM IR DSL.Fixed IR.Auto IR.Auto.Batch IR.Auto.FrameProof
set_option maxHeartbeats 16000000
set_option maxRecDepth 64000
def pairErrors : List ErrorDecl := declared_errors {ns}
def valid : List Deferred.Trace := [{valid}]
theorem checked : {prop} valid := by
  {replay}
#print axioms checked
""" + "".join(f"""
def invalid{n} : List Deferred.Trace := [{trace}]
example : {prop} invalid{n} ∨ True := by
  fail_if_success (left; {replay}; done)
  exact Or.inr True.intro
""" for n, trace in enumerate(mutations)) + """
end Hence.FixedRequest
""")
    out = compiler.fixed._lake("env", "lean", "--trust=0", "--stdin", source=req)
    assert "sorryAx" not in out and "FixedRequest.checked" in out, out


def check_edits(folder, package):
    renamed = folder / "Renamed.hence"
    text = SOURCE.read_text()
    renamed.write_text(text.replace("Account", "Holder"))
    cli("verify", renamed, package, reject="Expected.lean differs")
    swapped = folder / "Swapped.hence"
    swapped.write_text(text.replace("limit(owner, spender) -= amount", "limit(spender, owner) -= amount"))
    cli("build", swapped, folder / "invalid", reject="Unsupported account book")
    # With no constructor the same table reaches the ordinary source parser.
    missing = folder / "NoConstructor.hence"
    missing.write_text(text[:text.index("  constructor(")] + text[text.index("  external view"):])
    cli("build", missing, folder / "invalid", reject="Unsupported account book")
    copied = folder / "tampered"
    shutil.copytree(package, copied)
    claim = copied / "Expected.lean"
    original = claim.read_text()
    for statement in ("Batch.PairHistory.Properties ", "Batch.PairWrites.StaticPaths "):
        assert statement in original
        claim.write_text(original.replace(statement, "True ∨ " + statement))
        cli("verify", SOURCE, copied, reject="Expected.lean differs")
    claim.write_text(original)
    image = copied / "runtime.hex"
    image.write_text(image.read_text().strip() + "00\n")
    cli("verify", SOURCE, copied, reject="runtime.hex differs")
    # Rename one endpoint and change the rule for maximum allowances.
    finite = folder / "Finite.hence"
    finite.write_text(renamed.read_text().replace("external transfer(", "external send(").replace(
        "if limit(owner, spender) != 2^256 - 1 {\n      limit(owner, spender) -= amount\n    }",
        "limit(owner, spender) -= amount"))
    out = folder / "variant"
    cli("build", finite, out)
    cli("verify", finite, out)
    check_chain(out, "send", unlimited=False)
    checked = folder / "Checked.hence"
    checked.write_text(with_errors(text))
    check_static_barrier(checked.read_bytes())
    typed = folder / "errors"
    cli("build", checked, typed)
    result = cli("verify", checked, typed)
    assert "STATICCALL entry agrees" in result and "Conditional STATICCALL" not in result
    claim = (typed / "Expected.lean").read_text()
    assert ".Statics " in claim and "Batch.PairWrites.StaticPaths" in claim
    check_chain(typed, typed=True)

    # The ordinary error order is unchanged. The first attempted effect now
    # precedes the checks, so static callers must never see the typed payload.
    late = folder / "Late.hence"
    late.write_text(with_errors(text, after_move=True))
    exact = folder / "late"
    cli("build", late, exact)
    result = cli("verify", late, exact)
    assert "STATICCALL entry agrees" in result
    # Swap a single real image at a time. If both differ, runtime layout
    # recovery can reject the candidate before the creation code is checked.
    mixed = folder / "mixed"
    shutil.copytree(exact, mixed)
    for name in ("creation.hex", "runtime.hex"):
        assert (typed / name).read_bytes() != (exact / name).read_bytes()
        shutil.copyfile(typed / name, mixed / name)
        cli("verify", late, mixed, reject=f"{name} differs from local compilation")
        shutil.copyfile(exact / name, mixed / name)
    cli("verify", late, typed, reject=".hex differs from local compilation")
    check_chain(exact, typed=True, after_move=True)
    reordered = folder / "Reordered.hence"
    reordered.write_text(with_errors(text, balance_first=True))
    alt = folder / "balance-first"
    cli("build", reordered, alt)
    cli("verify", reordered, alt)
    check_chain(alt, typed=True, balance_first=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--package", type=Path, help="reuse a build and run the Cancun checks only")
    parser.add_argument("--balance-first", action="store_true", help="expect the balance-first typed variant with --package")
    parser.add_argument("--after-move", action="store_true", help="expect the post-effect typed variant with --package")
    args = parser.parse_args()
    if (args.balance_first or args.after_move) and not args.package:
        parser.error("--balance-first and --after-move require --package")
    if not __debug__:
        parser.error("assertions are required")
    if args.package:
        abi = json.loads((args.package / "abi.json").read_bytes())
        check_chain(args.package, typed=any(e["type"] == "error" for e in abi),
                    balance_first=args.balance_first, after_move=args.after_move)
    else:
        with TemporaryDirectory() as tmp:
            folder = Path(tmp)
            package = folder / "package"
            cli("build", SOURCE, package)
            result = cli("verify", SOURCE, package)
            assert "STATICCALL entry agrees" in result
            assert "Getter bodies agree with the source interpreter" in result
            assert "Constructor and non-static writes satisfy source equations" in result
            assert "book_bodies " in (package / "Request.lean").read_text()
            check_chain(package)
            check_edits(folder, package)
