import FormalEVM.Proof.Bundle.Calls
import FormalEVM.World.CodeDirect

/-! Check the entire runtime graph assembled by a deployment plan.
    An invocation names its code address. The machine determines every
    nested address and every receipt, including failures and rollbacks. -/
namespace FormalEVM.Proof.Bundle
open World World.Execution

def images (ds : List Item) := ds.map fun d => (d.target, d.image)

def Closed (ds : List Item) : Bool := Coverage.Direct.closed (images ds)

variable {ds : List Item} {j : State} {sender : Address} {nonce : Nat}

/-- A successful scan covers the final linked images, independently of
    which individual call sites were listed in the manifest. -/
theorem Installed.total (h : Installed ds j) (closed : Closed ds = true)
    {calls : List Invocation} (roots : ∀ i ∈ calls, i.frame.codeAt ∈ sites ds) :
    ∃ receipts final, series calls j = some (receipts,final) ∧
      receipts.length = calls.length := by
  induction calls generalizing j with
  | nil => exact ⟨[], j, rfl, rfl⟩
  | cons i rest ih =>
    have same : (i.enter j).ledger.code = j.ledger.code := by
      unfold Invocation.enter
      split <;> rfl
    have live : Coverage.Direct.Installed (images ds) (i.enter j) := by
      intro e mem
      obtain ⟨d,part,rfl⟩ := List.mem_map.mp mem
      exact h.of_code same d part
    have root : i.frame.codeAt ∈ (images ds).map Prod.fst := by
      simpa [images,sites,Function.comp_def] using roots i (by simp)
    obtain ⟨a,ran⟩ := Coverage.Direct.total (f := i.frame) closed live root
    have after := h.of_code (watchRun (protect := fun _ _ _ => True)
      (fun _ _ => trivial) same ran).2.2
    obtain ⟨as,k,ranTail,len⟩ := ih after (fun x m => roots x (by simp [m]))
    refine ⟨a::as,k,?_,by simp [len]⟩
    simp [series,ran,ranTail]

/-- No execution premise. Domain rules for methods are provided through
    Implements. Having a receipt does not require a successful exit. -/
def Executes (sender : Address) (ds : List Item) : Prop :=
  ∀ l, Free l ds → ∀ calls : List Invocation, (∀ i ∈ calls, i.frame.codeAt ∈ sites ds) →
    Deployed sender l ds (result l ds) ∧
    ∃ receipts final, series calls (result l ds) = some (receipts,final) ∧
      receipts.length = calls.length ∧
      WatchedSeries (Applies ds) calls (result l ds) receipts final ∧ Installed ds final

theorem Certified.execute (cert : Certified sender nonce ds) (closed : Closed ds = true) :
    Executes sender ds := by
  intro l free calls roots
  have deployed := cert.deployed l free
  obtain ⟨rs,k,ran,len⟩ := deployed.installed.total closed roots
  exact ⟨deployed,rs,k,ran,len,cert.lifetime l free calls rs k ran⟩

end FormalEVM.Proof.Bundle
