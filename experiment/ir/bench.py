"""Same Anvil scenarios and state checks for the reference, strict ABI build and IR."""
import sys
import json
from pathlib import Path

here = Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent / "dispatch"))
import measure

if not __debug__:
    raise RuntimeError("Assertions required")
name = sys.argv[1]
sys.path.insert(0,str(here.parent / name))
ref,_,strict = measure.images(name)
candidate = {k:(here/(name+"."+k+".hex")).read_text().strip() for k in strict}
assert strict == candidate
measure.ROLES = ["original","strict","ir"]
report = getattr(measure,name)([ref,strict,candidate])
assert report["variants"]["strict"] == report["variants"]["ir"]
assert all(row["strict"] == row["ir"] for row in report["calls"].values())
(here/(name+".gas.json")).write_text(json.dumps(report,indent=2)+"\n")
print(name,report["receipts"],report["successes"],[(v["runtime"]["bytes"],v["deploy"],
    v["successfulGas"],v["totalGas"]) for v in report["variants"].values()])
