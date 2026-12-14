import FormalEVM.Upgrade.Receipt

namespace FormalEVM.Upgrade
open EVM World.Examples.Quota
set_option maxRecDepth 5000

variable {i : Input} {e : Storage.Env} {st : Storage.State}
  {creator : World.Address} {s : DSL.State}

def checked (st : Storage.State) := (st.touch 1).touch 0

def checkFee (base : Nat) (st : Storage.State) :=
  base + Storage.sloadCost (st.warm 1) + 7 +
    Storage.sloadCost ((st.touch 1).warm 0) + 22

def migrated (st : Storage.State) (e : Storage.Env) := (checked st).store e 0 2

/-- Physical migration, with no initial assumption on unallocated storage.
    Reserved counters have value zero by the history of the old implementation. -/
theorem migrateStorage (reach : Reachable creator s) (rep : Represents st s)
    (first : s version = 1) (e : Storage.Env) :
    let post := migrated st e
    wordsOf post = layout.write (wordsOf st) .tag 2 ∧
    Represents post (switched s) ∧ Carry s (switched s) ∧
    Reachable creator (switched s) ∧ protocol.invariant (switched s) ∧
    (∀ k, k ≠ 0 → post.current k = st.current k) ∧
    (∀ a, post.current (slot (.spent a)).val = 0) := by
  have same : wordsOf (migrated st e) = layout.write (wordsOf st) .tag 2 :=
    words_store (checked st) e .tag 2
  obtain ⟨after,carry,ok,_,reserved⟩ := switchStorage reach first rep.model
  rw [← same] at after reserved
  have valid : (migrated st e).Valid := Storage.State.Valid.store
    (s := checked st) rep.valid e 0 (by decide)
  refine ⟨same,⟨valid,after⟩,carry,(migrate reach first).2.2.1,ok,?_,?_⟩
  · intro k ne; exact Storage.State.store_other (checked st) e ne
  · intro a
    have h := congrArg Fin.val (reserved a)
    simpa [wordsOf,Nat.mod_eq_of_lt (valid _ (slot (.spent a)).isLt)] using h

theorem authCheck (reach : Reachable creator s) (rep : Represents st s) :
    ((1 ^^^ (st.touch 1).current 0) ||| (e.caller ^^^ st.current 1)) = 0 ↔
      e.caller = creator.val ∧ s version = 1 := by
  have one : (st.touch 1).current 0 = s version := rep.atCell .tag
  have who : st.current 1 = creator.val :=
    (rep.atCell .administrator).trans (history reach).2.1
  rw [Nat.or_eq_zero_iff,Proof.xor_zero,Proof.xor_zero,one,who]
  exact ⟨fun h => ⟨h.2,h.1.symm⟩,fun h => ⟨h.2.symm,h.1⟩⟩

theorem upgradeGuard (reach : Reachable creator s) (rep : Represents st s)
    (hit : Matches .upgrade i) (e : Storage.Env) :
    Storage.Plain code i e {} st (checkFee 98 st)
      ⟨if e.caller = creator.val ∧ s version = 1 then 109 else reject,[],[]⟩ (checked st) := by
  have start : Storage.Plain code i e {} st 98 ⟨97,[1],[]⟩ st := located e st hit
  have p := Storage.join start (Storage.loadStep rfl (by simp))
  have q := Storage.join p (Paths.switchAuth _ _ _ _)
  have r := Storage.join q (Storage.loadStep rfl (by simp))
  have t := Storage.join r (Paths.switchCheck _ _ _ _ _)
  simp only [authCheck reach rep] at t
  exact t

/-- One equality covers the valid selector at every gas budget, every static
    mode, every caller including zero, and every reachable version. -/
theorem upgradeRun (reach : Reachable creator s) (rep : Represents st s)
    (hit : Matches .upgrade i) (e : Storage.Env) (gas : Nat) :
    Storage.run code i e gas st =
      if e.caller = creator.val ∧ s version = 1 then
        if e.static then (.exception,st)
        else if gas < needed (checkFee 98 st+5) (checked st) e 0 2 then (.exception,st)
        else (.done false [] (gas-paid (checkFee 98 st+5) (checked st) e 0 2),migrated st e)
      else if gas < checkFee 98 st+5 then (.exception,st)
      else (.done true [] (gas-(checkFee 98 st+5)),st) := by
  have guard := upgradeGuard reach rep hit e
  split
  next ok =>
    rw [ite_eq_left ok] at guard
    have ready := Storage.join guard (Paths.switchWrite _ _ _)
    split
    next static => exact noWrite ready rfl static gas
    next writable => exact written ready rfl rfl (Bool.eq_false_iff.mpr writable) gas
  next bad =>
    rw [ite_eq_right bad] at guard
    exact rejected (by simp) guard gas

theorem upgradeSuccess (reach : Reachable creator s) (rep : Represents st s)
    (hit : Matches .upgrade i) (e : Storage.Env) (gas left : Nat)
    (data : Bytes) (post : Storage.State) :
    Storage.run code i e gas st = (.done false data left,post) ↔
      e.caller = creator.val ∧ s version = 1 ∧ e.static = false ∧
      needed (checkFee 98 st+5) (checked st) e 0 2 ≤ gas ∧
      data = [] ∧ left = gas - paid (checkFee 98 st+5) (checked st) e 0 2 ∧
      post = migrated st e := by
  rw [upgradeRun reach rep hit]
  repeat' split
  all_goals simp_all <;> grind

theorem upgradeReceipt (reach : Reachable creator s) (rep : Represents st s)
    (hit : Matches .upgrade i) (env : e.Valid) :
    ∃ out t, protocol.admits "upgrade" (context .upgrade i e s) [] out t ∧
      Receipt i e st s .upgrade out t := by
  have start := upgradeGuard reach rep hit e
  have spec := upgrade_exact (c := context .upgrade i e s) (history reach).1
    (by simp [context, DSL.Ty.fits,env.1]) []
  have who := (history reach).2.1
  have empty : args .upgrade i = [] := rfl
  by_cases auth : e.caller = creator.val ∧ s version = 1
  · rw [ite_eq_left auth] at start
    have ready := Storage.join start (Paths.switchWrite _ _ _)
    cases w : e.static with
    | true =>
      refine ⟨blocked.toOutcome,s,(spec _ _).mpr ?_,.readonly w (noWrite ready rfl w)⟩
      simp [plan,context,who,empty,auth.1,auth.2,w]
    | false =>
      have ok := migrateStorage reach rep auth.2 e
      refine ⟨accepted.toOutcome,switched s,(spec _ _).mpr ?_,
        .commit (v := 0) (by decide) enough ok.2.1 rfl ?_ (written ready rfl rfl w)⟩
      · simp [plan,context,who,empty,auth.1,auth.2,w]
      · intro k ne
        exact ok.2.2.2.2.2.1 k (fun h => ne (congrArg some h))
  · rw [ite_eq_right auth] at start
    refine ⟨denied.toOutcome,s,(spec _ _).mpr ?_,.revert (rejected (by simp) start)⟩
    simp [context,empty,plan,who,auth]
    grind

end FormalEVM.Upgrade
