"""Check the real five-CREATE certificate and its deployment boundary in Lean."""
from pathlib import Path
from tempfile import TemporaryDirectory

import lake_build
import verify_market
import service_receipts
import verify_market_history as market


CONTROLS = """
namespace FormalEVM.Request
open Proof IR.Auto.Batch IR.Auto.ServiceReplay

-- The same theorem delivers the two separate DSL audits and a joint world
-- for calls alternating between the two Market instances in any order.
example (h : NetworkDelivery) : Histories site2 := h.2.2.2.1
example (h : NetworkDelivery) : Histories site3 := h.2.2.2.2.1
example (h : NetworkDelivery) :
    ServiceRoots.Histories [site2,site3] plan launched World.Execution.Coverage.Ordinary :=
  h.2.2.2.2.2

-- The pools have identical constructor and runtime images. Swapping the two
-- roles must still break both the receipt binding and the CREATE derivation.
def swapped := [site0,site1,site3,site2,site4]
example : ¬ Bundle.Placed creator 0 swapped := by unfold Bundle.Placed; native_decide
example : matchesPlan trace swapped = false := by native_decide
example : matchesPlan (trace.take 4) plan = false := by native_decide

def altered (f : ValueReplay.Transaction → ValueReplay.Transaction) :=
  matchesPlan (trace.modify 0 f) plan

example : [
    altered (fun t => {t with sender := site1.target}),
    altered (fun t => {t with input := [0]}),
    altered (fun t => {t with value := 1}),
    altered (fun t => {t with deploy := some 0}),
    altered (fun t => {t with limit := t.limit + 1}),
    altered (fun t => {t with used := t.used + 1}),
    altered (fun t => {t with logs := []}),
    altered (fun t => {t with result := .returned []})
  ].all (!·) = true := by native_decide
end FormalEVM.Request
"""


def main():
    files = verify_market.emit(service_receipts.ROOT / "examples/historical")
    directory = service_receipts.ROOT / "bench/results/v1-market/replay"
    with TemporaryDirectory() as tmp:
        path = Path(tmp) / "History.lean"
        _, report, trust = market.certify(files, directory, path)
        network = report["serviceNetwork"]
        assert network["deployments"] == 5 and network["roots"] == ["poolA", "poolB"]
        assert not network["oneRootPerHistory"] and not network["transactionFees"]
        assert network["auditScope"] == "singleRoot"
        assert network["interleaved"]["projectionRequires"] == ["ServiceRoots.Stable"]
        assert "Coverage.Network" in network["interleaved"]["guarantees"]
        assert any(".networkDelivery." in f["name"] for f in trust["additional"])
        assert {f["provider"] for f in trust["additional"]} == {"native_decide"}
        # Recompile only the shared definitions for the negative controls.
        pairs = service_receipts.read_images(files, directory)
        replay = service_receipts.Replay(directory, market.ROLES, "Market", pairs)
        data, _ = market.request(files, pairs, replay)
        path = Path(tmp) / "Controls.lean"
        path.write_text(data + CONTROLS)
        lake_build.run(service_receipts.ROOT, "env", "lean", "--trust=0", path, check=True)
    print("Verified both Market roots and rejected changed CREATE receipts")


if __name__ == "__main__":
    main()
