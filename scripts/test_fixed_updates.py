"""Regenerate local actions after changing arguments and backing slots."""
from dataclasses import replace
import json
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from backend import fixed, fixed_updates, lift, three_pool
from backend.fixed_update_image import checked, compile_runtime, infer

MODULE = "FormalEVM.Examples.FixedVault"
SOURCE = (ROOT / "FormalEVM/Examples/FixedVault.lean").read_text()
IMPORTS, BODY = SOURCE.split("/-!", 1)
SAMPLE = f"/-!{BODY}\nopen {MODULE}\n"


def compile_sample(sample):
    source = IMPORTS + fixed_updates.DRIVER.read_text() + sample
    source += "\ndef candidate := infer_updates methods using store\n"
    source += f"#eval {fixed_updates.EXPORT} candidate\n"
    return fixed_updates.Updates(json.loads(fixed._lake("env", "lean", "--stdin", source=source)))


def replay(sample, runtime):
    source = IMPORTS + "import FormalEVM.IR.Auto.UpdateReplay\n" + sample
    return source + runtime.certificate(methods="methods", storage="store", events="events")


# The manager moves to slot 3. The address check moves to offset 36, another
# is added at 68, and the non-eventful method now writes its *first* argument.
MOVED = (SAMPLE.replace('"admin" => s.manager, ', '')
         .replace('"until" => s.deadline', '"until" => s.deadline, "admin" => s.manager')
         .replace("right := b", "right := a")
         .replace("who : address, n : uint256", "n : uint256, who : address, signer : address")
         .replace("(msg.sender = s.manager)", "(msg.sender = s.manager ∧ signer = msg.sender)"))


def reject(source, *errors):
    result = subprocess.run(["lake", "env", "lean", "--trust=0", "--stdin"], cwd=ROOT,
                            input=source, text=True, capture_output=True)
    assert result.returncode and all(e in result.stdout for e in errors), result.stdout + result.stderr


def mutations(runtime):
    # Generate traces anew from *executable* mutations. Structure and byte
    # checks can pass but the DSL obligations must be rejected by the kernel.
    def mismatch(pc, old, new):
        code = bytearray(runtime.code)
        assert code[pc] == old
        code[pc] = new
        reject(replay(SAMPLE, replace(runtime, code=bytes(code))),
               "error: Type mismatch", "obligations (WidthGuard.Implements")

    code = runtime.code
    first = runtime.arms[0][2]
    second = runtime.arms[1][2]
    deadline = runtime.arms[-1][2]
    # address bit width, assignment argument, authorization comparison and number of indexed fields.
    mismatch(first+4, 160, 159)
    mismatch(code.index(bytes.fromhex("602435600255"), second)+1, 36, 4)
    mismatch(code.index(bytes.fromhex("5f543318"), deadline)+3, 0x18, 0x10)
    log = code.index(bytes.fromhex("60205fa2"), first)
    mismatch(log+3, 0xa2, 0xa1)
    assert code[log-33] == 0x7f
    mismatch(log-32, code[log-32], code[log-32] ^ 1)


def mixed(first):
    catalogue, _ = fixed.load(MODULE, MODULE+".abi")
    source = (f"import {MODULE}\nimport FormalEVM.IR.Auto.InferReads\n" + fixed.GETTERS.read_text()
              + f"\n#eval FormalEVM.IR.Auto.Surface.getters (infer_reads {MODULE}.reads using {MODULE}.store)\n")
    getters = fixed.Getters.parse(json.loads(fixed._lake("env", "lean", "--stdin", source=source)))
    order = first.names[:2] + getters.names + first.names[2:]
    runtime = compile_runtime(first, getters=getters, methods=catalogue, order=order)
    assert runtime.action_indices == (0, 1, 3, 4)
    assert ".word" in lift.trace(runtime.code, runtime.body_pc[2])
    cert = f"import {MODULE}\nimport FormalEVM.IR.Auto.UpdateReplay\n"
    cert += runtime.certificate(methods=MODULE+".mixed", storage=MODULE+".store", events=MODULE+".events")
    assert "theorem selected" in cert and "theorem certified" not in cert
    fixed._lake("env", "lean", "--trust=0", "--stdin", source=cert)
    print(f"Replayed 4 selected updates interleaved with a getter in {len(runtime.code)} bytes", flush=True)
    broken = {**catalogue, "current": (catalogue["current"][0], 0, False)}
    for methods, names in ((catalogue, order[:-1]), (catalogue, first.names*2), (broken, order)):
        try:
            compile_runtime(first, getters=getters, methods=methods, order=names)
        except ValueError:
            continue
        raise AssertionError("accepted an invalid catalogue or order")


def main():
    fixed._lake("build", "FormalEVM.IR.Auto.UpdateReplay", "FormalEVM.IR.Auto.InferUpdates",
                "FormalEVM.IR.Auto.InferReads", MODULE,
                "FormalEVM.ThreePool.Events", "FormalEVM.ThreePool.Proposals")
    a, cert = checked(MODULE, MODULE+".methods", MODULE+".store", MODULE+".events")
    assert "infer_updates" not in cert
    print(f"Replayed {len(a.arms)} local actions in {len(a.code)} bytes", flush=True)
    first = infer(MODULE, MODULE+".mixed", MODULE+".store", indices=[0,1,3,4])
    assert compile_runtime(first) == a
    mixed(first)
    moved = compile_sample(MOVED)
    assert first.rows["configure"]["types"] == ["address", "uint256"]
    assert moved.rows["configure"]["types"] == ["uint256", "address", "address"]
    assert first.rows["adjust"]["writes"] == [[2, ["arg", 1]]]
    assert moved.rows["adjust"]["writes"] == [[1, ["arg", 0]]]
    assert moved.rows["mark"]["writes"] == [[0, ["caller", 0]], [1, ["time", 0]]]
    assert first.rows["rotate"]["writes"] == [[1, ["slot", 2]], [2, ["slot", 1]]]
    b = compile_runtime(moved)
    assert a.code != b.code
    fixed._lake("env", "lean", "--trust=0", "--stdin", source=replay(MOVED, b))
    print(f"Replayed {len(b.arms)} modified actions in {len(b.code)} bytes", flush=True)
    reject(IMPORTS + "import FormalEVM.IR.Auto.InferUpdates\n" +
           SAMPLE.replace("right := b", "right := a+b") + """
def arithmetic := infer_updates methods using store
def missing := infer_updates methods selecting [4] using store
def duplicate (s : Vault) := store s ++ [s.manager]
def ambiguous := infer_updates methods selecting [0] using duplicate
""", "unsupported update source", "missing action at index 4", "ambiguous storage source")
    mutations(a)
    files = three_pool.artifacts()
    local = three_pool.updates()
    groups = [local.replay(mode) for mode in ("write", "event", "guarded")]
    assert list(map(len, groups)) == [4, 2, 2]
    assert sorted(sum(groups, [])) == sorted(local.names)
    for name in ("Code", "FlowHints", "EventHints", "ProposalHints"):
        assert files[name] == (ROOT / "FormalEVM/ThreePool" / f"{name}.lean").read_text()
    print(f"Fixed updates: {len(three_pool.updates().names)} unchanged pool actions, negative controls passed")


if __name__ == "__main__":
    main()
