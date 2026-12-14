"""Formula and cell .fem inputs are data. Lean checks the byte-indexed parsing witness."""
import re


def name(source):
    # The only source-dependent Lean identifier is the certificate namespace.
    # The selected closed parser in Lean handles the whole contract.
    if len(source.encode("utf-8")) > 4096:
        raise ValueError("contract exceeds 4096 bytes")
    found = re.match(r"[ \t\r\n]*contract[ \t\r\n]+([A-Za-z][A-Za-z0-9_]*)[ \t\r\n]*\{", source)
    if not found:
        raise ValueError("expected contract Name { ... }")
    return found[1]


def load(source, parser="BinarySource"):
    """Proposal stage only. Report the exact error from the checked parser."""
    return f"""  let c : DSL.Contract ← match DSL.{parser}.parse {list(source.encode("utf-8"))} with
    | .ok c => pure c
    | .error reason => throw (IO.userError reason)"""


def model(source, identifier="target", parser="BinarySource"):
    """A rejected parse cannot inhabit Translation, even for an empty model."""
    raw = list(source.encode("utf-8"))
    return f"""set_option maxRecDepth 32000
set_option maxHeartbeats 12000000

def {identifier}.sourceBytes : List Nat := {raw}
def {identifier} : DSL.Contract :=
  (DSL.{parser}.parse {identifier}.sourceBytes).toOption.getD {{name := "", methods := []}}
theorem {identifier}.translated :
    DSL.{parser}.Translation {identifier}.sourceBytes {identifier} :=
  ⟨by decide +kernel⟩
"""


def unit(source, parser="BinarySource"):
    ident = name(source)
    return f"""namespace FormalEVM.Examples
{model(source, ident, parser)}
theorem {ident}.checked : DSL.Contract.valid {ident} = true := by decide +kernel
end FormalEVM.Examples
"""
