"""Relocate a generated reader and certify its bytes against independent DSL inputs."""
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

import dynamic_abi
import lake_build

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from backend.generate import Image, jumpdests


def fixture(name, params, shift, declaration, mutation=None, *, query=False, guard=False):
    image = Image()
    image.emit("@reader JUMP")
    image.emit("STOP " * shift)
    image.emit("reject: DEST 0 0 REVERT reader: DEST")
    dynamic_abi.emit(image.emit, params)
    if query or guard:
        image.emit("0x8da5cb5b 224 SHL 0 STORE 32 0 4 0 19 SLOAD GAS STATICCALL")
    if guard:
        image.emit("ISZERO 32 RETURNDATASIZE LT OR 0 MLOAD CALLER XOR OR @reject JUMPI")
    image.emit("STOP")
    if mutation:
        mutation(image.source)
    code = image.link()
    labels = image.labels
    stem = "FormalEVM." + name
    result = dynamic_abi.render(stem, "parse", "action", code, 0, labels["reader"], params,
                                query=("registry", "identity", 19) if query or guard else None,
                                caller_reject=labels["reject"] if guard else None)
    rules = ['⟨[],.call ⟨.scalar "registry",identity,[],.abi,.closed⟩⟩'] if query or guard else []
    if guard:
        rules.append('⟨[],.require (.eq (.response 0) .sender) none⟩')
    rules = '[' + ','.join(rules) + ']'
    # The tiny test image starts directly at the reader stub, with no selector.
    # Actual selector handling is exercised by CurveLP.Arguments in ThreePool.Linked.
    prefix = f"""
namespace {stem}
open EVM
def code : EVM.Bytes := {list(code)}
theorem destinations : EVM.jumpdests code = {jumpdests(code)} := by decide +kernel
theorem rejectValid : IR.Region.reject code {labels['reject']} = true := by decide +kernel
inductive Method where | parse
def identity : DSL.Signature := ⟨"owner",[],.address,.view⟩
def action : DSL.Bounded.Action :=
  {{method := {{name := "parse", inputs := [], output := .unit, mutability := .nonpayable, body := {rules}}},
    params := {declaration}}}
def Accepts (_ : Method) (_ : Input) : Prop := True
def body (_ : Method) := 0
def price (_ : Method) := 0
theorem enter {{m : Method}} {{i : Input}} (_ : Accepts m i) (e : Storage.Env) (s : Storage.State) :
    Storage.Plain code i e {{}} s (price m) ⟨body m,[],[]⟩ s := Storage.Path.refl _ _
end {stem}
"""
    return prefix + "\nnamespace " + stem + result.split("namespace " + stem, 1)[1]


def denied(source, check="arguments", prop="Arguments", stop="theorem installedArguments"):
    # Fail if the emitted proof can possibly be accepted for the altered image.
    setup, proof = source.split(f"theorem {check} : {prop} code := by\n")
    proof, _ = proof.split(stop, 1)
    end = source.rsplit("\nend ", 1)[1]
    nested = "\n".join("    " + s for s in proof.splitlines())
    return setup + """example : True := by
  fail_if_success
    have accepted : """ + prop + " code := by\n" + nested + "\n  trivial\nend " + end


def main():
    params = (None, 0, None, 63, 32)
    decl = "[.scalar,.text 0,.scalar,.text 63,.text 32]"
    source = """import FormalEVM.Proof.Blocks
import FormalEVM.Proof.MemOps
import FormalEVM.IR.Auto.CallerGuard
"""
    source += fixture("Single", (17,), 1, "[.text 17]")
    source += fixture("Mixed", params, 260, decl, query=True)
    source += fixture("CheckedCaller", (None, 9), 3, "[.scalar,.text 9]", guard=True)
    for name, old, new in [("WrongCaller", "CALLER", "VALUE"), ("Short", "RETURNDATASIZE", "SIZE")]:
        try:
            forged = fixture(name, (8,), 2, "[.text 8]", lambda xs: xs.__setitem__(xs.index(old), new),
                             guard=True)
        except ValueError as err:
            assert name == "Short" and "missing return size" in str(err)
            continue
        source += denied(forged, "installedGuard", "InstalledGuard", "attribute [irreducible] InstalledGuard")
    for name, old, new in [("Target", "19", "20"), ("Selector", "0x8da5cb5b", "0x8da5cb5c")]:
        forged = fixture(name, (17,), 2, "[.text 17]", lambda xs: xs.__setitem__(xs.index(old), new),
                         query=True)
        source += denied(forged, "installedQuery", "InstalledQuery", "attribute [irreducible] InstalledQuery")
    try:
        fixture("Write", (17,), 2, "[.text 17]", lambda xs: xs.__setitem__(-2, "CALL"), query=True)
    except ValueError as err:
        assert "STATICCALL" in str(err)
    else:
        raise AssertionError("generated read-only certificate for a mutable call")
    source += denied(fixture("Wider", params, 260, decl.replace("63", "64")))
    source += denied(fixture("WrongSlot", params, 260, decl, lambda xs: xs.__setitem__(xs.index("36"), "4")))
    source += denied(fixture("WeakBound", params, 260, decl, lambda xs: xs.__setitem__(xs.index("63"), "64")))
    try:
        fixture("Absent", (8,), 3, "[.text 8]", lambda xs: xs.pop(-2))
    except ValueError as err:
        assert "missing branch" in str(err)
    else:
        raise AssertionError("generated certificate for a truncated reader")
    lake_build.build("FormalEVM.Proof.Blocks", "FormalEVM.Proof.MemOps", "FormalEVM.IR.Auto.CallerGuard")
    with TemporaryDirectory() as directory:
        probe = Path(directory) / "DynamicABI.lean"
        probe.write_text(source)
        lake_build.run(ROOT, "env", "lean", "--trust=0", str(probe), check=True)
    print("Verified relocated ABI readers, storage queries and caller checks, rejected nine changes")


if __name__ == "__main__":
    main()
