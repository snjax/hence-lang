"""Check the real five-CREATE certificate and its deployment boundary in Lean."""
from pathlib import Path
from tempfile import TemporaryDirectory

import lake_build
import verify_market
import service_receipts
import verify_market_history as market


CONTROLS = """
namespace Hence.Request
open Proof IR.Auto.Batch IR.Auto.ServiceReplay

-- The same theorem delivers the two separate DSL audits and a joint world
-- for calls alternating between the two Market instances in any order.
example (h : NetworkDelivery) : Histories site2 := h.2.2.2.1
example (h : NetworkDelivery) : Histories site3 := h.2.2.2.2.1
example (h : NetworkDelivery) :
    ServiceRoots.Histories [site2,site3] plan launched World.Execution.Coverage.Ordinary :=
  h.2.2.2.2.2.1

-- Choose independent key scopes for the two roots. The shared execution is
-- unconditional on storage stability, which is needed per audit only.
example (h : NetworkDelivery) (scope : World.Address → LP.Scope)
    (xs : List IR.Auto.ServiceReplay.Request)
    (fit : ServiceRoots.Admits [site2,site3] (fun j f => Market.Replay.Inputs (scope f.owner) j f)
      World.Execution.Coverage.Ordinary launched xs) :
    ∃ qs k, driveJournal launched xs = some (qs,k) ∧
      ∀ d ∈ [site2,site3], LP.Separate (scope d.target) →
        ServiceRoots.safeVisits d.target (fun _ => false) qs = true →
        ∃ last u, Market.Audit (scope d.target) DSL.empty
          ((ServiceRoots.selected d.target qs).map (RecordedCall.pack Exchange.Invocation.mk)) u ∧
          DSL.Exchange.Valid u ∧ DSL.Ambient.Clean u ∧ Exchange.Represents (scope d.target) last u ∧
          k.ledger.state.current d.target = last.current := by
  obtain ⟨qs,k,ran,_,_,_,_,each⟩ := h.2.2.2.2.2.2.1 scope xs fit
  refine ⟨qs,k,ran,?_⟩
  intro d mem sep stable
  obtain ⟨last,⟨u,audit,valid,clean,post⟩,slots⟩ := each d mem sep (.inl stable)
  exact ⟨last,u,audit,valid,clean,post,slots⟩

-- The independent account-book witness includes all nested and reverted
-- frames. Removing all but the creator cannot certify this workload.
example (h : NetworkDelivery) :
    Market.Replay.Book.Certified serviceSpec.result serviceRoots plan creator tokenSites
      launched accountBook workload := h.2.2.2.2.2.2.2.2.1

-- No supplied journal, successful run, address list or slot premise.
example (h : NetworkDelivery) (xs : List IR.Auto.ServiceReplay.Request)
    (fit : ServiceRoots.Admits plan (fun _ _ => True) World.Execution.Coverage.Ordinary launched xs) :
    Market.Replay.Results serviceSpec.result serviceRoots plan creator tokenSites launched xs :=
  h.2.2.2.2.2.2.2.1.1.2.1 xs fit

example (h : NetworkDelivery) (xs : List IR.Auto.ServiceReplay.Request)
    (ok : ServiceRoots.admission plan launched xs = true) :
    Market.Replay.Results serviceSpec.result serviceRoots plan creator tokenSites launched xs :=
  h.2.2.2.2.2.2.2.1.1.2.2 xs ok

example (h : NetworkDelivery) : ServiceRoots.Prefixes plan launched
    (Market.Replay.Results serviceSpec.result serviceRoots plan creator tokenSites launched) :=
  h.2.2.2.2.2.2.2.1.2.1

-- The verified account book discharges readiness. No execution hypothesis
-- or conflict alternative remains for future local calls.
example (h : NetworkDelivery) (xs : List IR.Auto.ServiceReplay.Request)
    (pass : Market.Replay.Book.preflight accountBook serviceRoots plan tokenSites xs = true) :
    ∃ qs k, driveJournal launched xs = some (qs,k) ∧
      Market.Replay.Book.Audited serviceSpec.result serviceRoots plan creator tokenSites
        launched accountBook xs qs k :=
  (h.2.2.2.2.2.2.2.1.2.2 accountBook h.2.2.2.2.2.2.2.2.1.1).1 xs pass

example (h : NetworkDelivery) (xs : List IR.Auto.ServiceReplay.Request) {qs k}
    (ran : driveJournal launched xs = some (qs,k))
    (direct : xs.all (ServiceRoots.inPlan plan) = true)
    (pass : Market.Replay.Book.covers accountBook serviceRoots tokenSites qs = true) :
    Market.Replay.Book.Audited serviceSpec.result serviceRoots plan creator tokenSites
      launched accountBook xs qs k :=
  (h.2.2.2.2.2.2.2.1.2.2 accountBook h.2.2.2.2.2.2.2.2.1.1).2 xs qs k ran direct pass

-- Run the actual CREATE images. Keep separate allowances on the pool and
-- token, discard a successful overwrite and read both original amounts.
private def call (site : Bundle.Item) (m : Exchange.Method) (args : List Nat) :
    IR.Auto.ServiceReplay.Request :=
  let data := EVM.write 4 (Exchange.entry m).tag ++ args.flatMap (EVM.write 32)
  {frame := ⟨site.target,site.target,creator,0,data,100000,false⟩,opening := some {}}

private def mixed := [
  call site2 .approve [site3.target.val,17],call site0 .approve [site3.target.val,23],
  {call site2 .approve [site3.target.val,99] with keep := false},
  call site0 .allowance [creator.val,site3.target.val],
  call site2 .allowance [creator.val,site3.target.val]]

-- The quote enters the token and then reverts. Its token balance read
-- still matters even though neither parent request uses an allowance.
private def interacting := [call site2 .setup [site0.target.val],
  call site2 .getEthToTokenInputPrice [1000000000]]

private def inspect (xs : List IR.Auto.ServiceReplay.Request) :=
  match driveJournal launched xs with
  | none => none
  | some (qs,_) => some (qs.map fun (q : RecordedCall) => (q.receipt.exit,q.receipt.observed.length),
      Market.Replay.Book.covers accountBook serviceRoots tokenSites qs,
      Market.Replay.Book.covers [creator.val] serviceRoots tokenSites qs)

example : Market.Replay.Book.preflight accountBook serviceRoots plan tokenSites mixed = true ∧
    Market.Replay.Book.preflight [creator.val] serviceRoots plan tokenSites mixed = false ∧
    inspect mixed = some ([1,1,1,23,17].map (fun n => (.returned (EVM.write 32 n),0)),true,false) := by
  native_decide

example : Market.Replay.Book.preflight accountBook serviceRoots plan tokenSites interacting = false ∧
    inspect interacting = some ([(.returned [],0),(.reverted [],1)],true,false) := by native_decide

example : workload.any (Market.Replay.Book.check [creator.val] serviceRoots plan tokenSites launched)
    = false := by native_decide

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
    altered (fun t => {t with access := [(site0.target.val,[0])]}),
    altered (fun t => {t with value := 1}),
    altered (fun t => {t with deploy := some 0}),
    altered (fun t => {t with limit := t.limit + 1}),
    altered (fun t => {t with used := t.used + 1}),
    altered (fun t => {t with logs := []}),
    altered (fun t => {t with result := .returned []})
  ].all (!·) = true := by native_decide
end Hence.Request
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
        assert network["auditScope"] == "singleRootAndStableProjections"
        assert network["interleaved"]["auditGuarantees"] == ["Market.Audit", "Exchange.Represents"]
        assert "LP.Separate" in network["interleaved"]["auditRequires"]
        assert network["interleaved"]["projectionRequires"] == ["ServiceRoots.Stable"]
        assert "Coverage.Network" in network["interleaved"]["guarantees"]
        inputs = network["interleaved"]["universal"]
        assert inputs["participants"] == verify_market.history_report()["funded"]["participants"]
        assert inputs["funded"]["checked"] == "Market.Replay.fundingCheck"
        assert inputs["prefixes"] == dict(theorem="ServiceRoots.Prefixes", inputs="allFiniteLists",
            checked="ServiceRoots.inspect", stop="ServiceRoots.Blocked")
        assert inputs["admission"] == dict(theorem="ServiceRoots.Decides",
            check="ServiceRoots.admission", workloadAccepted=True, inputs=168,
            checkedInputs="Market.Replay.CheckedInputs")
        assert any(".networkDelivery." in f["name"] and "fundingCheck" in f["claim"]
                   for f in trust["additional"])
        book = network["interleaved"]["book"]
        assert book["workloadAccepted"] and not book["conflictFallback"]
        assert any(".networkDelivery." in f["name"] and "Book.check" in f["claim"]
                   for f in trust["additional"])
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
