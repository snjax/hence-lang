"""The public accounts profile always proves deployment and conservation.

Only the approved local Lean source is executed. The package is compared
byte-for-byte against freshly generated files before the local Lean replay.
"""
from pathlib import Path
from tempfile import TemporaryDirectory

import fixed_accounts as accounts

MODULE = "FormalEVM.IR.Auto.Batch.AccountLayout"


def model(path, *, legacy=False):
    ns = path.stem
    if path.suffix != ".lean" or "." in ns:
        raise ValueError("expected a trusted Namespace.lean source")
    accounts.fixed.validate_names(ns)
    columns = f"account_columns _root_.{ns}.State"
    if legacy:
        guard = f"example : (declared_events {ns} : List Event) = [] := rfl\n"
        abi = """def abi : Interface := ⟨[], methods.map Endpoint.header, []⟩
def publicABI := Lean.toJson (abi.methods.map Header.json)"""
    else:
        guard = ""
        columns = f"{{ ({columns}) with events := declared_events {ns} }}"
        abi = accounts.PUBLIC_ABI
    return f"""import {MODULE}
import FormalEVM.DSL.Fixed.Json
{path.read_text()}
namespace FormalEVM.Request
open EVM DSL.Fixed IR IR.Auto IR.Auto.Batch
set_option maxRecDepth 32000
export _root_.{ns} (methods)
abbrev ctor := _root_.{ns}.init
def columns : Accounts.Columns _root_.{ns}.State := {columns}
def invariantOfSource : _root_.{ns}.State → Prop := declared_invariant {ns}
{guard}def fields := ((methods.filter (·.header.view)).map Accounts.propose).map (Accounts.field columns)
{abi}
end FormalEVM.Request
"""


def compare(directory, files):
    if directory.is_symlink() or {p.name for p in directory.iterdir()} != set(files):
        raise ValueError("expected the exact accounts package file set")
    for name, value in files.items():
        item = directory / name
        if item.is_symlink() or not item.is_file() or item.read_bytes() != value.encode():
            raise ValueError(f"accounts package differs from local compilation at {name}")


def run(action, path, directory, *, expected_calls=None, call_weights=None):
    if action not in ("build", "verify", "explain"):
        raise ValueError("unsupported accounts command")
    if action == "build" and (directory.is_symlink() or directory.exists()):
        raise FileExistsError(directory)
    source = model(path)
    accounts.fixed._lake("build", *accounts.MODULES)
    plan = accounts.infer(source)
    if not any(item["type"] == "event" for item in plan[2]):
        # Keep existing event-free packages reproducible. The legacy
        # statement independently checks that the catalogue is empty.
        source = model(path, legacy=True)
    match_code = None
    if action == "verify":
        from fixed_views import _image
        if directory.is_symlink() or (directory / "runtime.hex").is_symlink():
            raise ValueError("expected local accounts package files")
        try:
            match_code = _image(directory, "runtime")
        except ValueError:
            raise ValueError("accounts package differs from local compilation at runtime.hex") from None
    try:
        files = accounts.emit(*plan, deploy=True, conserve=True, expected_calls=expected_calls,
                              call_weights=call_weights, match_code=match_code)
    except ValueError as e:
        if match_code is not None and "runtime.hex" in str(e):
            raise ValueError("accounts package differs from local compilation at runtime.hex") from e
        raise
    # Mirror Accounts.spends on the ABI layout. Separation is scoped to the trace.
    spends = any(item["type"] == "function" and
                 [x["type"] for x in item["inputs"]] == ["address", "address", "uint256"]
                 for item in plan[2])
    assumption = (" Histories spending a permission require distinct LP.limit slots "
                  "for the address pairs covered by Accounts.Covers." if spends else "")
    if action == "explain":
        print(f"Accounts {path.stem}, total at slot 1, balances at slot 2 + owner")
        print("Methods", ", ".join(plan[0]))
        print("Requires zero initialization and conservation of the sum of balances." + assumption)
        return
    files.update(accounts.statements(source, files, deploy=True, conserve=True, condition=True))
    if action == "verify":
        compare(directory, files)
    size = accounts.check(source, files, deploy=True, conserve=True, condition=True)
    if action == "build":
        directory.parent.mkdir(parents=True, exist_ok=True)
        with TemporaryDirectory(dir=directory.parent) as tmp:
            stage = Path(tmp) / "package"
            stage.mkdir()
            for name, value in files.items():
                (stage / name).write_text(value)
            if directory.is_symlink() or directory.exists():
                raise FileExistsError(directory)
            stage.rename(directory)
    scope = "finite direct histories satisfying Accounts.Separated" if spends else "every finite direct history"
    print(f"Verified {path.stem}, {size} runtime bytes, kernel replay. "
          f"Supply equals all balances combined on {scope} "
          "after successful creation outside precompiles." + assumption)
    return files
