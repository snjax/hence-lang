import Hence.Market.Participants
import Hence.Market.Meter

/-! Forecast a direct swap from the prefix ledger and request. The parent
    uses the verified cost model. Only entered children run the interpreter. -/
namespace Hence.Market.Replay.Next
open IR.Auto IR.Auto.ServiceReplay World World.Execution
attribute [local irreducible] run project Direct.execute
set_option maxHeartbeats 500000
set_option maxRecDepth 30000

/-- The eight named entry points in the verified dispatch table. -/
def swapRows := Operation.all.filter fun
  | .direct .. => true
  | _ => false

private def evaluate (j : State) (f : Frame) : Option (Option Outcome) :=
  if f.data = [] then some (Direct.execute .receive j f)
  else match swapRows.find? (fun x => IR.Region.sig (Pure.input f) == x.row.tag) with
    | some (.direct d e send) => some (Direct.execute (Direct.Named.arm d e send) j f)
    | _ => none

private theorem exactResult {live : LP.Scope} {j : State} {f : Frame} {s : DSL.State}
    (h : Ready live j f s) {r : Option Outcome} (pass : evaluate j f = some r) :
    run j f = r := by
  unfold evaluate at pass
  split at pass
  next empty => exact (h.metered.empty empty).trans (Option.some.inj pass)
  · split at pass
    next d e send found =>
      have same := List.find?_some found
      have hit := Operation.hit (x := .direct d e send) (i := Pure.input f)
        (eq_of_beq same)
      exact (h.metered.swap d e send hit).trans (Option.some.inj pass)
    next => contradiction

/-- Outer none declines the request. The inner option is the exact execution
    result, including none for unsupported child execution. A revert or an
    exceptional halt instead has a receipt. No minimum gas is required. -/
def swap (who : List Nat) (owner : Address) (k : State) (i : Request) :=
  if i.frame.codeAt == owner && i.frame.owner == owner && decide (i.payable k) &&
      inBook (AddressBook.pairs who) (i.credit k) i.frame then
    evaluate (i.credit k) i.frame
  else none

def Swaps (who : List Nat) (owner : Address) (k : State) : Prop :=
  ∀ i r, swap who owner k i = some r →
    driveJournal k [i] = r.map (fun o => ([i.record k o],i.settle k o))

theorem swaps {who : List Nat} {owner : Address} {k : State} {s : DSL.State}
    (img : k.ledger.code owner = code) (native : World.Calls.precompile owner = false)
    (valid : DSL.Exchange.Valid s) (clean : DSL.Ambient.Clean s)
    (rep : Exchange.Represents (fun a b => (a,b) ∈ AddressBook.pairs who) (project k owner) s)
    (sep : LP.Separate (fun a b => (a,b) ∈ AddressBook.pairs who)) :
    Swaps who owner k := by
  intro i r pass
  unfold swap at pass
  split at pass
  next ok =>
    simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
    obtain ⟨⟨⟨site,own⟩,pay⟩,book⟩ := ok
    obtain ⟨bound,used⟩ := inBook.sound book
    have ready : Ready (fun a b => (a,b) ∈ AddressBook.pairs who) (i.credit k) i.frame s :=
      ⟨by rw [site,native],by rw [i.images,site,img],site.trans own.symm,
       bound,valid,clean,rep.same (by simp only [project,i.slots,own]),sep,used⟩
    have eq := exactResult ready pass
    cases r <;> simp [driveJournal,pay,eq]
  next => contradiction

end Hence.Market.Replay.Next
