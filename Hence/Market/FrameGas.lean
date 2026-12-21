import Hence.Market.StateHistory
import Hence.IR.Auto.ServiceFundedHistory

/-! One budget function shared by the generated report and the replay.
    The actual classifier chooses the role. No successful return, trusted
    peer, or off-chain choice of a method is needed. -/
namespace Hence.Market.Replay
open IR IR.Auto DSL.Exchange.Full World World.Execution
set_option maxRecDepth 16000
set_option maxHeartbeats 500000
attribute [local irreducible] run project

def Witness.roleBudget (w : Witness) (actions : List Nat) (body : EVM.Bytes) : Option Role → Nat
  | .some (.getter _) => 2942
  | .some (.update _) => 76115
  | .some (.quote r) => ServiceQuotes.budget w.plan r none
  | .some (.direct r) => w.swapBudget actions body (some r) {}
  | .some (.routed r) => w.routeBudget actions body r {}
  | .some (.liquidity m) => w.liquidityBudget actions body m {} none
  | .none => w.swapBudget actions body none {}

def Witness.callBudget (w : Witness) (actions : List Nat) (body : EVM.Bytes) (f : Frame) :=
  w.roleBudget actions body (w.selected f)

/-- Only reads and quotes avoid writes on every admitted execution.
    In particular, even the no-selector receiver acquires the lock. -/
def Role.isView : Role → Bool
  | .getter _ | .quote _ => true
  | _ => false

def Witness.viewFrame (w : Witness) (f : Frame) : Bool :=
  (w.selected f).any Role.isView

variable {actions : List Nat} {boot body : EVM.Bytes} {base total : Nat} {w : Witness}
  {p : DSL.Service.Program} {live : LP.Scope} {j : State} {f : Frame} {s : DSL.State} {o : Outcome}

private theorem localExit {m : Exchange.Method} {cap : Nat}
    (h : LocalOutcomes p live j f s m cap) (rw : f.readOnly = false)
    (ran : run j f = some o) :
    o.exit = .reverted [] ∨ ∃ data, o.exit = .returned data := by
  obtain ⟨out,t,_,receipt⟩ := h
  rw [LocalExit] at receipt
  split at receipt
  · obtain ⟨_,_,eq,_⟩ := receipt
    cases Option.some.inj (ran.symm.trans eq)
    exact .inr ⟨_,rfl⟩
  · obtain ⟨_,_,_,eq⟩ := receipt
    cases Option.some.inj (ran.symm.trans eq)
    exact .inl rfl
  · simp [rw] at receipt
  · contradiction

theorem Checked.callFunded (h : Checked actions boot body base total w)
    (src : DSL.Service.Translation actions imports p)
    (img : ServiceReplay.Installed body j f) (fit : Inputs live j f)
    (sep : LP.Separate live) (st : StateAt p live (project j f.owner) s)
    (free : ¬ Gate.locked j f.owner) (allowed : ¬ ServiceReplay.denied p (Pure.input f))
    (mode : f.readOnly = false ∨ w.viewFrame f = true) (gas : w.callBudget actions body f ≤ f.gas)
    (ran : run j f = some o) :
    o.exit = .reverted [] ∨ ∃ data, o.exit = .returned data := by
  let token : Address := ⟨DSL.Exchange.token s,st.valid.metadata.token⟩
  let factory : Address := ⟨DSL.Exchange.factory s,st.valid.metadata.factory⟩
  have rw {r : Option Role} (row : w.selected f = r) (writes : r.any Role.isView = false) :
      f.readOnly = false := mode.resolve_right (by rw [Witness.viewFrame,row,writes]; decide)
  have direct (rw : f.readOnly = false) (call : ServiceTradeEntry.Call) (sel : ServiceTradeEntry.Selected w.trades call f)
      (paid : w.swapBudget actions body call {} ≤ f.gas) :=
    ServiceSwapGas.unpriced (h.swapFunding (token:=token) src sel img.image img.native
      st.represented.token img.direct fit.1.balance fit.1.payment {}) ran rw paid
  unfold Witness.callBudget at gas
  rcases h.selected src allowed with ⟨empty,row⟩ | ⟨r,mem,c,row⟩
  · rw [row] at gas
    exact direct (rw row rfl) none empty gas
  rw [row] at gas
  cases r with
  | getter m =>
    have mbr := Witness.member mem
    have dec := h.decodeGetter src allowed mbr c
    obtain ⟨_,_,bill⟩ := h.views.run mbr img.image img.native (Decidable.of_not_not free)
      dec st.represented st.valid (fit.2 _ dec)
    obtain ⟨_,need,_,limit,receipt⟩ := bill.current
    have bound := GatedBucket.cost_bound h.views.decoding.admission.router.checked
      h.updates.bounded (Pure.input f)
    change 2942 ≤ f.gas at gas
    have paid : need ≤ f.gas := Nat.le_trans limit
      (Nat.le_trans (by unfold Bucket.gateCost; split <;> omega) gas)
    rw [ite_eq_right (Nat.not_lt.mpr paid)] at receipt
    cases Option.some.inj (ran.symm.trans receipt)
    exact .inr ⟨_,rfl⟩
  | update m =>
    have mbr := Witness.member mem
    exact localExit (h.updateOutcomes src mbr c allowed img.image img.native free fit.1
      st.represented st.valid st.clean (fit.2 _ (h.decodeUpdate src allowed mbr c)) sep gas) (rw row rfl) ran
  | quote r =>
    exact h.prices.unpriced r (Witness.member mem) j f token img.image img.native c.hit
      st.represented.token fit.1.balance gas ran
  | direct r => exact direct (rw row rfl) (some r) ⟨Witness.member mem,c.hit⟩ gas
  | routed r =>
    have post := h.routeFunding (r:=r) (token:=token) (factory:=factory) src (Witness.member mem)
      c.hit img.image img.native img.direct fit.1.balance st.represented.token
      (fun _ => st.represented.factory) {} (ServiceRouteGas.unmetered _ _ _)
      (fun _ => ServiceStaticGas.unmetered _ _)
    have same : ServiceRouteGas.Budgets.policy {} r = {} := by simp [ServiceRouteGas.Budgets.policy]
    rw [same] at post
    exact ServiceSwapGas.unpriced post ran (rw row rfl) gas
  | liquidity m =>
    have post := h.liquidityFunding (m:=m) src c.hit img.image img.native st.represented st.valid
      fit.1.balance fit.1.payment {} none (fun _ => ServiceStaticGas.unmetered _ _)
    have same : (m.branch (project j f.owner)).policy {} none = {} := by
      cases m.branch (project j f.owner) <;> rfl
    rw [same] at post
    exact ServiceSwapGas.unpriced post ran (rw row rfl) gas


def Witness.refusalBudget (w : Witness) : Nat :=
  ServiceReplay.refusalBudget w.plan w.gates w.refusalCap

def lockBudget : Nat := 120

private instance (prog : DSL.Service.Program) (i : EVM.Input) :
    Decidable (ServiceReplay.denied prog i) := by
  unfold ServiceReplay.denied
  cases (ServiceRoute.route prog i).1 <;> infer_instance

/-- Decide which budget applies using the actual lock, calldata and value.
    A static frame may always reject and may execute a read-only method. -/
def Witness.funded (w : Witness) (actions : List Nat) (body : EVM.Bytes)
    (p : DSL.Service.Program) (j : State) (f : Frame) : Prop :=
  if j.ledger.state.transient f.owner 0 ≠ 0 then lockBudget ≤ f.gas
  else if ServiceReplay.denied p (Pure.input f) then w.refusalBudget ≤ f.gas
  else (f.readOnly = false ∨ w.viewFrame f = true) ∧ w.callBudget actions body f ≤ f.gas

def Witness.fundedHistory (w : Witness) (actions : List Nat) (body : EVM.Bytes)
    (p : DSL.Service.Program) (live : LP.Scope) : Prop :=
  ServiceReplay.FundedHistory body p (Inputs live) (StateAt p live) (Applied actions w p live)
    w.protection (w.funded actions body p)

theorem Checked.fundedFrame (h : Checked actions boot body base total w)
    (src : DSL.Service.Translation actions imports p) (sep : LP.Separate live)
    (img : ServiceReplay.Installed body j f) (fit : Inputs live j f)
    (pre : StateAt p live (project j f.owner) s) (gas : w.funded actions body p j f)
    (ran : run j f = some o) :
    o.exit = .reverted [] ∨ ∃ data, o.exit = .returned data := by
  unfold Witness.funded at gas
  split at gas
  · rename_i locked
    rw [Option.some.inj (ran.symm.trans (h.safety.locked img.image img.native locked))]
    unfold lockBudget at gas
    exact .inl (by rw [Gate.refusal, ite_eq_right (Nat.not_lt.mpr gas)])
  · rename_i free
    split at gas
    · rename_i denied
      obtain ⟨_,_,stopped⟩ := h.views.decoding.deniedFunded h.refusalCosts src
        img.image img.native denied gas
      cases Option.some.inj (ran.symm.trans stopped)
      exact .inl rfl
    · rename_i allowed
      exact h.callFunded src img fit sep pre free allowed gas.1 gas.2 ran

theorem Checked.fundedHistory (h : Checked actions boot body base total w)
    (src : DSL.Service.Translation actions imports p) (sep : LP.Separate live) :
    w.fundedHistory actions body p live := by
  apply (h.stateHistory src sep).funded (h.classifiedRule src sep) Applied.result
  exact fun {_ _ _ _} => h.fundedFrame src sep

theorem Required.fundedHistory {lp exchange}
    (h : Required lp exchange actions boot body base total)
    (src : DSL.Service.Translation actions (dependencies lp exchange) p) :
    ∃ raw w, Sources lp exchange actions raw ∧
      StateHistory raw boot body base total w (dependencies lp exchange) actions ∧
      ∀ {live}, LP.Separate live → w.fundedHistory raw body p live := by
  obtain ⟨raw,w,sources,checked,_,history⟩ := h.checked
  exact ⟨raw,w,sources,history,fun {_} sep =>
    checked.fundedHistory (sources.translation.mp src) sep⟩
end Hence.Market.Replay
