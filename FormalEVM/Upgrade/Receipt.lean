import FormalEVM.Upgrade.Dispatch

namespace FormalEVM.Upgrade
open EVM World.Examples.Quota
set_option maxRecDepth 5000

def wordsOf (st : Storage.State) : World.Store :=
  fun k => Fin.ofNat _ (st.current k.val)

structure Represents (st : Storage.State) (s : DSL.State) : Prop where
  valid : st.Valid
  model : Rep (wordsOf st) s

theorem Represents.atCell {st s} (rep : Represents st s) (k : Cell) :
    st.current (slot k).val = s k.key := by
  have h : (wordsOf st (slot k)).val = s k.key := rep.model k
  simpa [wordsOf,Nat.mod_eq_of_lt (rep.valid _ (slot k).isLt)] using h

theorem words_store (st : Storage.State) (e : Storage.Env) (k : Cell) (v : World.Word) :
    wordsOf (st.store e (slot k).val v.val) = layout.write (wordsOf st) k v := by
  funext x
  by_cases same : x = slot k
  · subst x
    apply Fin.ext
    simp [wordsOf,World.Layout.write,layout]
  · rw [layout.frame _ _ _ same]
    unfold wordsOf
    rw [Storage.State.store_other _ _ (fun h => same (Fin.ext h))]

/-- The sole persistent word a successful invocation is allowed to change.
    The view may warm slots but cannot change any of their values. -/
def target (i : Input) (e : Storage.Env) : Method → Option Nat
  | .upgrade => some 0
  | .setLimit => some (2 + 2 * arg i 0)
  | .consume => some (3 + 2 * e.caller)
  | .available => none

def context (m : Method) (i : Input) (e : Storage.Env) (s : DSL.State) : DSL.Context :=
  {args := args m i, sender := e.caller, read := s, static := e.static}

def payload (m : Method) (v : Nat) : Bytes :=
  if m = .available then write 32 v else []

theorem outputType (m : Method) :
    (method m).output = (if m = .available then .uint else .unit) := by
  cases m <;> rfl

/-- An exact executable receipt. Gas after an SSTORE can be positive, even
    when the call would have failed with less than 2301 gas before it. -/
inductive ReceiptFor (image : Bytes) (i : Input) (e : Storage.Env) (st : Storage.State) (s : DSL.State)
    (m : Method) : DSL.Outcome → DSL.State → Prop where
  | commit {v cost need : Nat} {post : Storage.State} {t : DSL.State}
      (fit : v < modulus) (enough : cost ≤ need)
      (model : Represents post t) (logs : post.logs = st.logs)
      (frame : ∀ k, some k ≠ target i e m → post.current k = st.current k)
      (run : ∀ gas, Storage.run image i e gas st =
        if gas < need then (.exception,st)
        else (.done false (payload m v) (gas-cost),post)) :
      ReceiptFor image i e st s m ⟨.success v,[]⟩ t
  | revert {cost : Nat}
      (run : ∀ gas, Storage.run image i e gas st =
        if gas < cost then (.exception,st) else (.done true [] (gas-cost),st)) :
      ReceiptFor image i e st s m denied.toOutcome s
  | readonly (static : e.static = true)
      (run : ∀ gas, Storage.run image i e gas st = (.exception,st)) :
      ReceiptFor image i e st s m blocked.toOutcome s

abbrev Receipt := ReceiptFor code

variable {i : Input} {e : Storage.Env} {st t : Storage.State}
  {fee key v pc : Nat} {stk : List Nat}

theorem rejected (small : stk.length ≤ 2)
    (p : Storage.Plain code i e {} st fee ⟨reject,stk,[]⟩ t) (gas : Nat) :
    Storage.run code i e gas st =
      if gas < fee+5 then (.exception,st) else (.done true [] (gas-(fee+5)),st) := by
  have r : Storage.Plain code i e ⟨reject,stk,[]⟩ t 5 ⟨152,0::0::stk,[]⟩ t := by
    refine Storage.first (g := 1) (b := ⟨150,stk,[]⟩) (t := t) rfl (by simp; omega) ?_
    refine Storage.first (g := 2) (b := ⟨151,0::stk,[]⟩) (t := t) rfl (by simp; omega) ?_
    refine Storage.first (g := 2) (b := ⟨152,0::0::stk,[]⟩) (t := t) rfl (by simp; omega) ?_
    exact .refl _ _
  exact Storage.stop (r := true) (data := []) (Storage.join p r) rfl gas

theorem malformed (bad : ∀ m, ¬Matches m i) (e : Storage.Env) (st : Storage.State) :
    ∃ cost, ∀ gas, Storage.run code i e gas st =
      if gas < cost then (.exception,st) else (.done true [] (gas-cost),st) := by
  obtain ⟨fee,h⟩ := (invalid_iff i).mpr bad
  have run := locate i e st
  rw [h] at run
  obtain ⟨stk,small,p⟩ := run
  exact ⟨_,rejected small p⟩

def needed (fee : Nat) (t : Storage.State) (e : Storage.Env) (key v : Nat) :=
  fee + max 2301 (Storage.writePrice t e key v)

def paid (fee : Nat) (t : Storage.State) (e : Storage.Env) (key v : Nat) :=
  fee + Storage.writePrice t e key v

theorem enough : paid fee t e key v ≤ needed fee t e key v :=
  Nat.add_le_add_left (Nat.le_max_right _ _) _

variable {image : Bytes}

theorem written (p : Storage.Plain image i e {} st fee ⟨pc,[key,v],[]⟩ t)
    (op : (image[pc]?.getD 0).toNat = 0x55)
    (stop : Storage.step image i e ⟨pc+1,[],[]⟩ (t.store e key v) = .halt 0 false [])
    (w : e.static = false) (gas : Nat) :
    Storage.run image i e gas st =
      if gas < needed fee t e key v then (.exception,st)
      else (.done false [] (gas-paid fee t e key v),t.store e key v) := by
  have q := p.trans (Storage.writeStep op w (by simp))
  rw [Storage.finish q stop, Nat.add_zero, Nat.max_eq_left q.cost_le_need,
    Nat.max_eq_right (Nat.le_add_right _ _)]
  rfl

theorem noWrite (p : Storage.Plain image i e {} st fee ⟨pc,[key,v],[]⟩ t)
    (op : (image[pc]?.getD 0).toNat = 0x55) (w : e.static = true) (gas : Nat) :
    Storage.run image i e gas st = (.exception,st) :=
  Storage.fail p (Storage.staticWrite op w) gas

end FormalEVM.Upgrade
