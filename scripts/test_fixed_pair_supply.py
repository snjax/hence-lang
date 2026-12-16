"""Check the optional LP supply law against the provider's own storage projection."""
import fixed_views as views

ROOT = views.fixed.ROOT
TOKEN = ROOT / "examples/fixed/Token.lean"
CREDITS = ROOT / "tests/FixedCredits.lean"


def check(source, idx, methods, *, wrong=False):
    ns = source.stem
    program = source.read_text()
    if wrong:
        # Preserve the ABI, transfer semantics and the original invariant.
        assert "view totalSupply() : uint256 => s.issued" in program
        program = program.replace("view totalSupply() : uint256 => s.issued",
                                  "view totalSupply() : uint256 => s.precision")
    method = f"Asset.Supply accountBase condition _root_.{ns}.methods"
    tactic = f"verify_supply _root_.{ns}.methods at {idx} using condition"
    test = (f"example : True := by\n  fail_if_success have invalid : {method} := by {tactic}\n  trivial"
            if wrong else f"example : {method} := by {tactic}")
    # Ordinary token users need transfer and balance laws, even when a
    # supply read cannot be justified. The additional claim is opt-in.
    lean = "import FormalEVM.IR.Auto.Batch.PairSupply\n" + views._prelude(ns, program) + f"""
namespace FormalEVM.FixedRequest
open IR.Auto.Batch
set_option maxRecDepth 12000
set_option maxHeartbeats 650000
example : Asset.Standard accountBase _root_.{ns}.methods := by
  verify_asset _root_.{ns}.methods at {methods}
{test}
end FormalEVM.FixedRequest
"""
    views.fixed._lake("env", "lean", "--trust=0", "--stdin", source=lean)


def main():
    views.build_modules("IR.Auto.Batch.PairSupply", *views.address_modules(TOKEN.read_text()))
    check(TOKEN, 0, "1, 3, 5")
    check(CREDITS, 1, "0, 5, 3")
    check(CREDITS, 1, "0, 5, 3", wrong=True)
    print("Verified totalSupply for Token and FixedCredits, rejected an unrelated scalar")


if __name__ == "__main__":
    main()
