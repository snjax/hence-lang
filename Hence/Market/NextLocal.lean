import Hence.Market.Participants

/-! Forecast a direct call from the audited pool state. Only the admission
    check reads the ledger, and it does not run the next call. -/
namespace Hence.Market.Replay.Next
open IR.Auto IR.Auto.ServiceReplay World World.Execution
attribute [local irreducible] run project Exchange.localResult
set_option maxHeartbeats 500000
set_option maxRecDepth 30000

/-- Sufficient frame gas including dispatch and the gate, excluding intrinsic gas. -/
def gas := 115 + LP.reserve

def forecast (s : DSL.State) (m : Exchange.Method) (f : Frame) :=
  Exchange.localResult s {caller := f.sender.val, static := f.readOnly} (Pure.input f) m

def predicted (m : Exchange.Method) (r : DSL.Outcome × DSL.State) : Exit :=
  match r.1.result with
  | .success n => .returned (Exchange.output m n)
  | .failure .empty => .reverted []
  | .failure _ => .exception

/-- A static violation burns all supplied gas. Otherwise the charge is
    bounded by the sufficient frame budget, even if more gas was supplied. -/
def Matches (s : DSL.State) (m : Exchange.Method) (f : Frame) (o : Outcome) :=
  o.exit = predicted m (forecast s m f) ∧ o.observed = [] ∧
    match (forecast s m f).1.result with
    | .failure .staticViolation => f.readOnly = true ∧ o.gasLeft = 0
    | .failure (.typed ..) => False
    | _ => ∃ cost ≤ gas, o.gasLeft = f.gas - cost

theorem predict {s : DSL.State} {m : Exchange.Method} {j : State} {f : Frame} {live : LP.Scope}
    (native : World.Calls.precompile f.codeAt = false) (img : j.ledger.code f.codeAt = code)
    (free : j.ledger.state.transient f.owner 0 = 0)
    (internal : Exchange.localCall m) (ok : Exchange.Decodes m (Pure.input f)) (v : DSL.Exchange.Valid s)
    (rep : Exchange.Represents live (project j f.owner) s) (sep : LP.Separate live)
    (used : Exchange.Uses live (context j f) (Pure.input f) m) (enough : gas ≤ f.gas) :
    ∃ o, run j f = some o ∧ Matches s m f o := by
  obtain ⟨out,t,spec,execution⟩ := localFrame native img free internal ok v rep sep used
  have eq : (out,t) = forecast s m f := (Exchange.local_iff internal ok
    (e := {caller := f.sender.val, static := f.readOnly}) f.sender.isLt v).mp ((spec _ _).mpr rfl)
  unfold Matches
  rw [← eq]
  generalize (out,t) = r at execution ⊢
  cases execution with
  | success _ _ _ _ _ bill | failure bill =>
    obtain ⟨cost,_,price,le,done⟩ := bill
    rw [ite_eq_right (Nat.not_lt.mpr (Nat.le_trans le enough))] at done
    exact ⟨_,done,rfl,rfl,cost,Nat.le_trans price le,rfl⟩
  | staticViolation ro done => exact ⟨_,done,rfl,rfl,ro,rfl⟩

/-- A proposed method is checked against the actual input. A fresh opening
    clears the transient gate, even after an interacting prefix. -/
def check (who : List Nat) (owner : Address) (k : State) (m : Exchange.Method) (i : Request) :=
  i.frame.codeAt == owner && i.frame.owner == owner && i.opening.isSome &&
    decide (i.payable k) && decide (gas ≤ i.frame.gas) && localMethod m i.frame &&
    pairsIn (AddressBook.pairs who) i.frame

def Direct (who : List Nat) (owner : Address) (k : State) (s : DSL.State) :=
  ∀ m i, check who owner k m i = true →
    ∃ o, driveJournal k [i] = some ([i.record k o],i.settle k o) ∧ Matches s m i.frame o

theorem direct {who : List Nat} {owner : Address} {k : State} {s : DSL.State}
    (img : k.ledger.code owner = code) (native : World.Calls.precompile owner = false)
    (valid : DSL.Exchange.Valid s)
    (rep : Exchange.Represents (fun a b => (a,b) ∈ AddressBook.pairs who) (project k owner) s)
    (sep : LP.Separate (fun a b => (a,b) ∈ AddressBook.pairs who)) :
    Direct who owner k s := by
  intro m i pass
  simp only [check,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at pass
  obtain ⟨⟨⟨⟨⟨⟨site,own⟩,start⟩,pay⟩,enough⟩,allowed⟩,pairs⟩ := pass
  obtain ⟨internal,dec⟩ := localMethod.sound allowed
  have free : (i.credit k).ledger.state.transient i.frame.owner 0 = 0 := by
    obtain ⟨op,h⟩ := Option.isSome_iff_exists.mp start
    unfold Request.credit World.Calls.Ledger.transfer
    dsimp only
    split <;> simp [Request.before,Invocation.enter,h,Opening.enter]
  obtain ⟨o,ran,forecasted⟩ := predict (j := i.credit k) (f := i.frame)
    (by rw [site,native]) (by rw [i.images,site,img]) free internal dec valid
    (rep.same (by simp only [project,i.slots,own])) sep (pairsIn.sound pairs _ m dec) enough
  exact ⟨o,by simp [driveJournal,pay,ran],forecasted⟩

end Hence.Market.Replay.Next
