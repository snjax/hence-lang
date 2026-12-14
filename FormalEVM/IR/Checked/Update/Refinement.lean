import FormalEVM.IR.Checked.Update.Contract

/-! A client-facing consequence of the exact metered interpreter equation.
    Users can reason about a snapshot, a vector of replacements and a return
    value without carrying a storage journal through every argument. -/
namespace FormalEVM.IR.Checked.Update
open World World.Execution
open DSL.Checked (Update)
set_option maxHeartbeats 600000

/-- Slots outside the list preserve their previous contents. -/
def replaceAll (initial : Nat → Nat) : List Nat → List Nat → Nat → Nat
  | k::ks, v::vs => replaceAll (fun i => if i = k then v else initial i) ks vs
  | _, _ => initial

theorem replaceAll.untouched {initial : Nat → Nat} {k : Nat} {ks vs : List Nat}
    (skip : k ∉ ks) : replaceAll initial ks vs k = initial k := by
  induction ks generalizing initial vs with
  | nil => rfl
  | cons a as ih =>
    cases vs with
    | nil => rfl
    | cons v vs =>
      simp only [List.mem_cons,not_or] at skip
      rw [replaceAll,ih skip.2,ite_eq_right skip.1]

theorem replaceAll.at_key {initial : Nat → Nat} {k v : Nat} {ks vs : List Nat}
    (unique : ks.Nodup) (write : (k,v) ∈ ks.zip vs) :
    replaceAll initial ks vs k = v := by
  induction ks generalizing initial vs with
  | nil => simp at write
  | cons a as ih =>
    cases vs with
    | nil => simp at write
    | cons y ys =>
      simp only [List.nodup_cons] at unique
      simp only [List.zip_cons_cons,List.mem_cons,Prod.mk.injEq] at write
      rw [replaceAll]
      rcases write with ⟨rfl,rfl⟩|w
      · rw [replaceAll.untouched unique.1,ite_eq_left rfl]
      exact ih unique.2 w

private theorem committed (e : EVM.Storage.Env) (s : EVM.Storage.State) (ks vs : List Nat) :
    (Slots.commit e s ks vs).post.current = replaceAll s.current ks vs ∧
    (Slots.commit e s ks vs).post.logs = s.logs := by
  induction ks generalizing s vs with
  | nil => exact ⟨rfl,rfl⟩
  | cons k ks ih =>
    cases vs with
    | nil => exact ⟨rfl,rfl⟩
    | cons v vs => exact ih (s.store e k v) vs

private theorem warm_logs (s : EVM.Storage.State) (ks : List Nat) :
    (Slots.warm s ks).logs = s.logs := by
  induction ks generalizing s with
  | nil => rfl
  | cons k ks ih => exact ih (s.touch k)

/-- This projection deliberately omits the gas-dependent warmth and refund.
    Both are determined by the exact theorem `Certified.source`. -/
structure Applied (p : Plan) (d : Update) (j : State) (f : World.Frame)
    (a : Outcome) (vs : List Nat) (v : Nat) : Prop where
  arguments : d.accepts (Entry.args d.names.length (Pure.input f))
  returned : a.exit = .returned (EVM.write 32 v)
  values : d.eval (p.keys.map (j.ledger.state.current f.owner)) j.ledger.state.timestamp.val
    (Entry.args d.names.length (Pure.input f)) = some (vs ++ [v])
  size : vs.length = (writes d p).length
  static : f.readOnly = true → writes d p = []
  slots : a.pending.ledger.state.current f.owner =
    replaceAll (j.ledger.state.current f.owner) (writes d p) vs
  others : ∀ who, who ≠ f.owner →
    a.pending.ledger.state.current who = j.ledger.state.current who
  logs : a.pending.ledger.state.logs = j.ledger.state.logs
  transient : a.pending.ledger.state.transient = j.ledger.state.transient
  balances : a.pending.ledger.balance = j.ledger.balance
  code : a.pending.ledger.code = j.ledger.code
  nonce : a.pending.ledger.nonce = j.ledger.nonce

def Refines (p : Plan) (d : Update) (j : State) (f : World.Frame) (r : Option Outcome) : Prop :=
  ∃ a, r = some a ∧ a.observed = [] ∧
    ((a.pending = j ∧ (a.exit = .exception ∨ a.exit = .reverted [])) ∨
     (Entry.valid d.selector d.names.length (Pure.input f) ∧ ∃ vs v, Applied p d j f a vs v))

variable {p : Plan} {d : Update} {j : State} {f : World.Frame}

private theorem exception : Refines p d j f (some ⟨j,.exception,0,[]⟩) :=
  ⟨_,rfl,rfl,.inl ⟨rfl,.inl rfl⟩⟩

private theorem denied_ok (fee gas : Nat) : Refines p d j f (observe j f.owner
    (denied (project j f.owner) fee gas)) := by
  unfold denied
  split <;> simp only [observe,patch_project,Pure.observed,↓reduceIte]
  · exact exception
  · exact ⟨_,rfl,rfl,.inl ⟨rfl,.inr rfl⟩⟩

theorem receipt_refines (pc reject paid : Nat)
    (accept : d.accepts (Entry.args d.names.length (Pure.input f)))
    (ok : Entry.valid d.selector d.names.length (Pure.input f)) :
    Refines p d j f (receipt d p j f pc reject paid (Entry.args d.names.length (Pure.input f))) := by
  unfold receipt
  dsimp only
  split
  · exact exception
  unfold result
  dsimp only
  split
  · exact denied_ok _ _
  next ys run =>
    have len : ys.length = (writes d p).length + 1 := by
      rw [Pipeline.Outputs.length run]
      simp [DSL.Checked.Update.outputs,writes,DSL.Checked.Update.indices]
    unfold settle
    split
    · simp only [observe,patch_project,Pure.observed]
      exact exception
    next writable =>
      dsimp only
      split
      · simp only [observe,patch_project,Pure.observed]
        exact exception
      let vs := ys.take (writes d p).length
      let v := ys[(writes d p).length]?.getD 0
      have cut : ys = vs ++ [v] := by
        have suffix : ys.drop (writes d p).length = [v] := by
          unfold v
          rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_nil_of_le (by omega)]
          simp [List.getElem?_eq_getElem (show (writes d p).length < ys.length by omega)]
        rw [← suffix]
        exact (List.take_append_drop _ _).symm
      have facts := committed (context j f) (Slots.warm (project j f.owner) p.keys.reverse)
        (writes d p) vs
      simp only [Slots.warm_current,warm_logs] at facts
      refine ⟨_,rfl,rfl,.inr ⟨ok,vs,v,?_⟩⟩
      refine ⟨accept,rfl,run.trans (congrArg some cut),?_,?_,?_,?_,facts.2,rfl,rfl,rfl,rfl⟩
      · simp [vs,len]
      · intro h
        exact Classical.byContradiction fun hw => writable ⟨h,hw⟩
      · simp only [patch,ite_true]
        exact facts.1
      · intro who other
        simp only [patch,ite_eq_right other]

theorem bill_refines (p : Plan) (d : Update) (j : State) (f : World.Frame) :
    Refines p d j f (bill d p j f) := by
  unfold bill
  dsimp only
  split
  · unfold checkedReceipt
    dsimp only
    split
    · exact receipt_refines _ _ _ (by assumption) (by assumption)
    · exact denied_ok _ _
  · exact denied_ok _ _

theorem Certified.refines {raw : List Nat} {init rt : EVM.Bytes} {base boot total tag count : Nat}
    (h : Certified raw init rt base boot total tag count p) :
    ∃ d, (DSL.Source.CheckedUpdate.parse raw).toOption = some d ∧ valid d p ∧
      ∀ j f, j.ledger.code f.codeAt = rt → World.Calls.precompile f.codeAt = false →
        Words (p.keys.map (project j f.owner).current) →
        Refines p d j f (World.Execution.run j f) := by
  obtain ⟨d,source,_,_,slots,body⟩ := h.source
  refine ⟨d,source,slots,fun j f code native words => ?_⟩
  rw [body j f code native words]
  exact bill_refines _ _ _ _

end FormalEVM.IR.Checked.Update
