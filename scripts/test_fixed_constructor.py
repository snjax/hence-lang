"""Infer constructor hints, emit EVM and replay a generic certificate on the actual bytes."""
import json
import os
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from backend import constructor, fixed

MODEL = """
open FormalEVM DSL.Fixed
open scoped FormalEVM.DSL.Fixed

def slots (xs : List Nat) := xs
def validState (_ : List Nat) := True
def base : Constructor (List Nat) :=
  creation (msg) (asset: address, n: uint256) => do
    return [asset,n,msg.sender,n,99,0]
def guarded : Constructor (List Nat) :=
  creation (_msg) (n: uint256, who: address) => do
    require (n ≠ 0 ∧ who ≠ 0)
    return [0,who,n]
def pair : Constructor (List Nat) :=
  creation (_msg) (x: address, y: address) => do
    require (x ≠ y)
    return [x,y]
def several : Constructor (List Nat) :=
  creation (msg) (x: address, assets: address[2]) => do
    require (assets[1] ≠ assets[0])
    require (x ≠ 0 ∧ assets[0] ≠ x)
    let untilTime ← DSL.Checked.add msg.time 3600
    return [assets[1],x,untilTime,assets[0]]
def deployer : Constructor (List Nat) :=
  creation (msg) () => do return [msg.sender,0]
def blank : Constructor (List Nat) :=
  creation (_msg) () => do return []
def timeout : Constructor (List Nat) :=
  creation (msg) (assets: address[2], n: uint256) => do
    require (assets[1] ≠ 0)
    let untilTime ← DSL.Checked.add msg.time 3600
    return [assets[1],0,n,untilTime,assets[0]]
-- The two successful sample runs and the zero probes cannot detect a change at 17.
def conditional : Constructor (List Nat) :=
  creation (msg) (asset: address, n: uint256) => do
    return [asset,n,msg.sender,n,if n = 17 then 100 else 99,0]
"""
CASES = ("base", "guarded", "pair", "several", "deployer", "blank", "timeout", "conditional")
RUNTIME = bytes.fromhex("602a5f5260205ff3") + bytes(8)


def proposals():
    source = "import FormalEVM.DSL.Fixed.Syntax\n" + fixed.CONSTRUCTOR.read_text() + MODEL
    for name in CASES:
        source += f"\n#eval FormalEVM.IR.Auto.Batch.Timed.printPlan {name} slots\n"
    lines = fixed._lake("env", "lean", "--stdin", source=source).splitlines()
    if len(lines) != len(CASES):
        raise AssertionError(lines)
    return {name: json.loads(row) for name, row in zip(CASES, lines)}


def check_cancun(plan):
    """Replay the same timed array plan on Anvil, including the initcode limit."""
    sys.path.insert(0, str(ROOT / "experiment/erc20"))
    import chain
    from scenario import word

    def args(*values):
        return b"".join(n.to_bytes(32, "big") for n in values)

    with chain.anvil() as rpc:
        sender = rpc.call("eth_accounts")[0]
        standard = args(1, 2, 3)
        gas = None
        for allow in (False, True):
            code = constructor.creation(RUNTIME, **plan, allow_suffix=allow)

            def tx(data, value=0):
                return {"from": sender, "gas": hex(2_000_000),
                        "data": "0x" + (code + data).hex(), "value": hex(value)}

            for bad in [b"", standard[:-1], args(0, 2, 3), args(1, 1, 3), args(1, 2, 2),
                        args(1, 2, 2**160), args(1, 2**160, 3) + b"\xff"]:
                assert rpc.query(tx(bad)) == (False, "0x")
            assert rpc.query(tx(standard, 1)) == (False, "0x")
            assert rpc.query(tx(standard + b"\x00", 1)) == (False, "0x")
            size = len(code) + len(standard)
            for tail in (b"", b"\x00", b"\x5b", bytes(32), b"\xff" * 33, b"\x60\x00\xfd" * 37):
                call = tx(standard + tail)
                if tail and not allow:
                    assert rpc.query(call) == (False, "0x")
                    continue
                receipt = rpc.send(call)
                assert receipt["status"] == "0x1"
                address = receipt["contractAddress"]
                assert rpc.call("eth_getCode", address, "latest") == "0x" + RUNTIME.hex()
                block = rpc.call("eth_getBlockByNumber", receipt["blockNumber"], False)
                now = int(block["timestamp"], 16)
                rpc.check([("eth_getStorageAt", [address, hex(k), "latest"], "0x" + word(n))
                           for k, n in enumerate([3, 1, now + 3600, 2, 0])], "fixed ABI prefix")
                # Only charged for transaction bytes and additional initcode words.
                cost = int(receipt["gasUsed"], 16)
                if gas is None:
                    gas = cost
                extra_words = (size + len(tail) + 31) // 32 - (size + 31) // 32
                assert cost == gas + 16 * len(tail) - 12 * tail.count(0) + 2 * extra_words
                assert rpc.send(dict(call, gas=hex(cost)))["status"] == "0x1"
                denied = rpc.send(dict(call, gas=hex(cost - 1)))
                assert denied["status"] == "0x0" and not denied["logs"]
                if denied["contractAddress"]:
                    assert rpc.call("eth_getCode", denied["contractAddress"], "latest") == "0x"

        # The initcode ceiling counts the entire transaction, including ignored bytes.
        maximum = standard + bytes(49152 - size)
        assert rpc.query(tx(maximum)) == (True, "0x" + RUNTIME.hex())
        try:
            rpc.query(tx(maximum + b"\x00"))
        except RuntimeError as exc:
            assert "initcode" in str(exc).lower(), exc
        else:
            raise AssertionError("oversized creation input admitted")
    print("Cancun: exact and prefix plans, lengths, guards, slots, fee and one-gas-short rollback checked")


def main():
    fixed._lake("build", "FormalEVM.IR.Auto.Batch.Infer", "FormalEVM.IR.Auto.Batch.Replay",
                "FormalEVM.DSL.Fixed.Syntax")
    plans = proposals()
    if plans["base"] != plans.pop("conditional"):
        raise AssertionError("control failed to agree on all sampled runs")
    imports = "import FormalEVM.DSL.Fixed.Syntax\nimport FormalEVM.IR.Auto.Batch.Replay\n"
    request = [imports, MODEL, "set_option maxHeartbeats 2000000\nset_option maxRecDepth 16000",
               "#print axioms FormalEVM.IR.Auto.Batch.Timed.run",
               "#print axioms FormalEVM.IR.Auto.Batch.Timed.Verified.progressWithSuffix"]
    for name, plan in plans.items():
        width = plan.pop("width")
        code = constructor.creation(RUNTIME, **plan)
        if name == "blank" and (len(code) != len(RUNTIME)+29 or width != 0):
            raise AssertionError("empty constructor acquired extra code or storage")
        pairs = {"pair": [[0, 1]], "several": [[0, 1], [1, 2]]}
        if plan.get("distinct") != pairs.get(name) or ("distinct" in plan) != (name in pairs):
            raise AssertionError(f"{name}: wrong pair checks {plan}")
        if (name in ("timeout", "several")) != (plan["deadline"] is not None):
            raise AssertionError("wrong deadline")
        ns = "Probe_" + name
        request.append(f"namespace {ns}\n" + constructor.plan_decl(**plan))
        request.append(f"""open FormalEVM IR.Auto.Batch
def body : EVM.Bytes := {list(RUNTIME)}
def init : EVM.Bytes := {list(code)}
theorem checked : Timed.Verified init body creationPlan {name} slots validState := by
  verify_constructor with []
#print axioms checked
example : Timed.checked {list(code[:1]+bytes([code[1]^1])+code[2:])} body creationPlan = false := by
  decide +kernel
""")
        prefix = constructor.creation(RUNTIME, **plan, allow_suffix=True)
        if code[4] != 0x18 or prefix != code[:4] + b"\x10" + code[5:]:
            raise AssertionError("expected exactly one header opcode change")
        request.append(constructor.plan_decl(**plan, allow_suffix=True).replace(
            "def creationPlan", "def prefixPlan"))
        request.append(f"""def prefixInit : EVM.Bytes := {list(prefix)}
theorem prefixChecked : Timed.Verified prefixInit body prefixPlan {name} slots validState := by
  verify_constructor with []
#print axioms prefixChecked
example : Timed.checked init body prefixPlan = false := by decide +kernel
example : Timed.checked prefixInit body creationPlan = false := by decide +kernel
-- Even when the suffix is allowed, the CODECOPY width is fixed by the ABI.
example : Timed.checked (prefixInit.set 18 {prefix[18] ^ 1}) body prefixPlan = false := by
  decide +kernel
""")
        if name == "base":
            request.append("""example : True := by
  fail_if_success
    have wrong : Timed.Verified init body creationPlan conditional slots validState := by
      verify_constructor with []
  trivial
""")
        wrong = dict(plan)
        if name == "base":
            wrong["bindings"] = plan["bindings"][:-1]
        elif name == "guarded":
            wrong["nonzero"] = [0]
        elif name == "pair":
            del wrong["distinct"]
        elif name == "several":
            wrong["distinct"] = [[0, 1], [0, 2]]
        elif name == "timeout":
            wrong["deadline"] = None
        else:
            wrong["bindings"] = [*plan["bindings"], (width, "lit", 1)]
        bad_init = constructor.creation(RUNTIME, **wrong)
        request.append(constructor.plan_decl(**wrong).replace("def creationPlan", "def otherPlan"))
        # The bytes really do implement the mistaken plan. Reject the plan itself.
        request.append(f"""def otherInit : EVM.Bytes := {list(bad_init)}
example : Timed.checked otherInit body otherPlan = true := by decide +kernel
example : True := by
  fail_if_success
    have wrong : Timed.Verified otherInit body otherPlan {name} slots validState := by
      verify_constructor with []
  trivial
""")
        request.append(f"end {ns}\n")
        print(f"{name}  {len(code)} init bytes  {width} slots", flush=True)
    report = fixed._lake("env", "lean", "--trust=0", "--stdin", source="\n".join(request))
    proofs = ["FormalEVM.IR.Auto.Batch.Timed.run", "FormalEVM.IR.Auto.Batch.Timed.Verified.progressWithSuffix"]
    proofs.extend(f"Probe_{name}.{proof}" for name in plans for proof in ("checked", "prefixChecked"))
    for proof in proofs:
        if f"'{proof}' depends on axioms: [propext, Classical.choice, Quot.sound]" not in report:
            raise AssertionError(report)
    print("All constructors checked in both modes, mismatched plans and altered code rejected")
    if os.environ.get("FIXED_ANVIL") == "1":
        if not __debug__:
            raise RuntimeError("assertions required")
        check_cancun(plans["several"])


if __name__ == "__main__":
    main()
