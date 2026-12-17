"""Prove a named relation between successful calls in a trusted local Lean model."""
import re
from pathlib import Path
from tempfile import TemporaryDirectory

import auto_trust
import lake_build

NAME = r"[A-Za-z_]\w*(?:\.[A-Za-z_]\w*)*"
BINDING = """
namespace FormalEVM.Request
theorem delivered : Required := Generated.relation
#print axioms delivered
end FormalEVM.Request
"""


def prove(source, name, out, trust):
    if not re.fullmatch(NAME, name, re.ASCII):
        raise ValueError("expected a qualified Lean definition name")
    if source.suffix != ".lean":
        raise ValueError("expected a trusted local Lean file")
    model = source.read_text()
    # These are build hints. Lean itself elaborates the complete local model.
    modules = re.findall(rf"^import[ \t]+(FormalEVM\.{NAME})\b", model, re.MULTILINE | re.ASCII)
    tactic = auto_trust.Tactics(trust)
    imports = ["FormalEVM.Automation.Checked"]
    if tactic.solver:
        imports.append("FormalEVM.Automation.Solver")
    auto_trust.check_output(out, trust)
    lake_build.build(*dict.fromkeys(imports + modules))
    expected = "".join(f"import {mod}\n" for mod in imports) + model + f"""

namespace FormalEVM.Request
def Required : Prop := _root_.{name}
end FormalEVM.Request
"""
    proof = f"""
namespace FormalEVM.Generated

theorem relation : Request.Required := by
  unfold Request.Required _root_.{name}
  checked_relation
  all_goals {tactic.arithmetic}

end FormalEVM.Generated
"""
    with TemporaryDirectory() as tmp:
        report = auto_trust.check(
            {"Certificate.lean": "import Expected\n" + proof}, Path(tmp),
            expected + '#eval IO.println "ABI []"\n', "import Certificate\n" + BINDING,
            trust, ("Generated",))
    auto_trust.publish(out, expected + proof + BINDING, report)
    if out is None and report is None:
        print(f"Verified {name}")
