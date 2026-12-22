"""Source-only laws on binary pure methods, optionally lifted to both placements."""
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from auto_ast import expr
from auto_spec import quote, term
from auto_trust import ProofOutput
import binary_source
import formula
import lake_build
import verify


RULES = {
    "floor-quotient": "floorQuotient",
    "between-inputs": "betweenInputs",
}


def law(rule):
    if rule not in RULES:
        raise ValueError("unknown --property rule, expected " + " or ".join(RULES))
    return "DSL.Property.Binary." + RULES[rule]


def expression(source, method, folder):
    """Reuse the checked parser. The proposal supplies no Lean text."""
    request = folder / "Expression.lean"
    request.write_text(f"""import Hence.DSL.BinarySource
import Hence.DSL.Json
open Lean Hence
deriving instance ToJson for DSL.Expr

def main : IO Unit := do
{binary_source.load(source)}
  let some m := c.method {quote(method)} | throw (IO.userError "missing pure method")
  IO.println (toJson m.result).compress
""")
    return term(expr(json.loads(formula.lean("--run", request))))


def generate(source, method, rule, tree):
    if rule == "floor-quotient":
        solve = """  by_cases h : y = 0
  · simp [floorQuotient,Expr.output,Expr.eval,h]
  · have bound := Nat.lt_of_le_of_lt (Nat.div_le_self x y) hx
    simp [floorQuotient,Expr.output,Expr.eval,h,Ty.fits,bound]
    exact ⟨Nat.div_mul_le_self x y,Nat.lt_mul_div_succ x (Nat.pos_of_ne_zero h)⟩"""
    else:
        solve = """  simp [betweenInputs,Expr.output,Expr.eval,Ty.fits] <;>
    first | omega | (refine ⟨_, ⟨?_,rfl⟩, ?_⟩ <;> omega)"""
    return f"""import Hence.DSL.Property.Binary
namespace Hence.ModelCertificate
open DSL DSL.Property.Binary
{binary_source.model(source)}
set_option linter.unusedSimpArgs false
theorem certified : Claim target.sourceBytes {quote(method)} {law(rule)} := by
  refine ⟨target,target.translated,?_⟩
  apply prove {tree} (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro x y hx hy ctx
{solve}
end Hence.ModelCertificate
"""


def certify(source, method, rule, proof, folder):
    expected = f"""import Hence.DSL.Property.Binary
import Hence.DSL.Json
namespace Hence.Request
{binary_source.model(source)}
def Delivery := DSL.Property.Binary.Claim target.sourceBytes {quote(method)} {law(rule)}
def exportABI : IO Unit := IO.println ("ABI " ++ (DSL.abiJson target.abi).compress)
#eval exportABI
end Hence.Request
"""
    binding = """import Expected
import Certificate
set_option maxRecDepth 32000
theorem Hence.Request.delivered : Hence.Request.Delivery :=
  Hence.ModelCertificate.certified
#print axioms Hence.Request.delivered
"""
    verify.replay({"Certificate.lean": proof}, folder, expected, binding, inventory="property-binary")


def prove(args):
    rule, method = args.property
    law(rule)
    quote(method)
    output = ProofOutput(args.out, None, args.check, "binary property")
    source = args.source.read_bytes().decode()
    name = binary_source.name(source)
    if args.package:
        import library_forward
        import place
        address, approved = place.selection(method, args.at, args.sender, args.nonce, args.peer_package)
        supplied = library_forward.packet(args.package)
    formula.WORK.mkdir(exist_ok=True)
    lake_build.build("Hence.DSL.Property.Binary", "Hence.DSL.Json")
    with TemporaryDirectory(dir=formula.WORK) as tmp:
        folder = Path(tmp)
        proof = generate(source, method, rule, expression(source, method, folder))
        output.compare(proof)
        try:
            certify(source, method, rule, proof, folder)
        except SystemExit as error:
            raise ValueError(f"Could not prove {rule} for {name}.{method} in the source model. "
                             f"Proof failure alone is inconclusive.\n{error}") from error
    if args.package:
        lake_build.build(*library_forward.LIBRARY_SUPPORT, "Hence.Proof.LibraryCreate",
                         "Hence.Proof.LibraryProperty")
        plan = None if args.sender is None else place.derive(args.sender, args.nonce or 0)
        if plan:
            address = plan["library"]
        with TemporaryDirectory(dir=formula.WORK) as tmp:
            place.paired(source, Path(tmp), method, address, plan, approved, supplied,
                         property_request=(rule, proof))
    output.finish(proof, None)
    print(f"Proved {rule} for {name}.{method} over every uint256 input pair in the source model.")
    if args.package:
        print(f"Transferred the same law to inline and STATICCALL in {args.package} for decoded "
              "calls with sufficient gas. The linked client also requires available call depth "
              f"and the verified library at {address}.")
