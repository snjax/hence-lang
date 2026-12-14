import FormalEVM.Upgrade.Creation
import FormalEVM.Upgrade.Methods

namespace FormalEVM.Upgrade
open EVM World.Examples.Quota

def Installed (creator : World.Address) (st : Storage.State) : Prop :=
  ∃ s, Reachable creator s ∧ Represents st s

variable {creator : World.Address} {st t : Storage.State}

theorem genesisInstalled (creator : World.Address) (addr : Nat)
    (access : Deployment.AccessList) :
    Installed creator (Creation.installed creator.val addr access) :=
  ⟨genesis creator,created creator,Creation.initialModel creator addr access⟩

theorem Installed.admin (ready : Installed creator st) : st.current 1 = creator.val := by
  obtain ⟨_,reach,rep⟩ := ready
  exact (rep.atCell .administrator).trans (history reach).2.1

theorem Installed.tag (ready : Installed creator st) :
    st.current 0 = 1 ∨ st.current 0 = 2 := by
  obtain ⟨s,reach,rep⟩ := ready
  have range := (invariant.mp (history reach).1).2.2.2
  have eq : st.current 0 = s version := rep.atCell .tag
  omega

/-- The contract state survives transaction boundaries, where the warm set,
    original values, refund accounting, and log collection may be reset. -/
theorem Installed.refresh (ready : Installed creator st) (same : t.current = st.current) :
    Installed creator t := by
  obtain ⟨s,reach,rep⟩ := ready
  refine ⟨s,reach,?_,?_⟩
  · intro k hk; rw [same]; exact rep.valid k hk
  · have eq : wordsOf t = wordsOf st := by funext x; unfold wordsOf; rw [same]
    rw [eq]; exact rep.model

/-- No call to the deployed image can lower the version, change the admin,
    or escape the storage representation. A successful transition from V1
    to V2 is possible only via the admin's non-static upgrade entrypoint. -/
theorem Installed.step (ready : Installed creator st) (i : Input) {e : Storage.Env}
    (env : e.Valid) (gas : Nat) :
    let result := Storage.run code i e gas st
    result.1 ≠ .unsupported ∧ Installed creator result.2 ∧
    st.current 0 ≤ result.2.current 0 ∧
    (result.2.current 0 ≠ st.current 0 →
       Matches .upgrade i ∧ e.caller = creator.val ∧ e.static = false ∧
       st.current 0 = 1 ∧ result.2.current 0 = 2 ∧
       ∀ k, k ≠ 0 → result.2.current k = st.current k) := by
  have old := ready.tag
  obtain ⟨s,reach,rep⟩ := ready
  have prev : Installed creator st := ⟨s,reach,rep⟩
  dsimp only
  by_cases bad : ∀ m, ¬Matches m i
  · obtain ⟨_,rejected⟩ := malformed bad e st
    rw [rejected]
    split <;> simp [prev]
  obtain ⟨m,hit⟩ := Classical.not_forall.mp bad
  have hit := Classical.byContradiction hit
  obtain ⟨out,t,call,run⟩ := methods reach rep hit env
  cases run with
  | revert reverted =>
    rw [reverted]
    split <;> simp [prev]
  | readonly _ failed => rw [failed]; simp [prev]
  | @commit v cost need post t fit enough model logs frame run =>
    have later : Installed creator post := ⟨_,.step reach call,model⟩
    have full := run gas
    rw [full]
    split
    next low => simp [prev]
    next high =>
      refine ⟨by simp,later,?_,?_⟩
      · have next := later.tag
        have a : st.current 0 = s version := rep.atCell .tag
        have b : post.current 0 = t version := model.atCell .tag
        have stable := (stable_step call).1.2
        have once : post.current 0 = 1 → st.current 0 = 1 :=
          fun h => a.trans (stable (b.symm.trans h)).1
        simp only
        omega
      · intro changed
        have up : m = .upgrade := by
          apply Classical.byContradiction
          intro h
          apply changed
          exact frame 0 (by cases m <;> simp [target] at h ⊢ <;> omega)
        subst m
        rw [ite_eq_right high] at full
        obtain ⟨who,one,writable,_,_,_,eq⟩ := (upgradeSuccess reach rep hit e gas _ _ post).mp full
        subst post
        exact ⟨hit,who,writable,(rep.atCell .tag).trans one,
          Storage.State.store_at _ _ _ _,(migrateStorage reach rep one e).2.2.2.2.2.1⟩

inductive History (creator : World.Address) : Storage.State → Prop where
  | deployed (addr : Nat) (access : Deployment.AccessList) :
      History creator (Creation.installed creator.val addr access)
  | call {st : Storage.State} (pre : History creator st)
      (i : Input) {e : Storage.Env} (env : e.Valid) (gas : Nat) :
      History creator (Storage.run code i e gas st).2
  | refresh {st post : Storage.State} (pre : History creator st)
      (same : post.current = st.current) : History creator post

theorem History.installed (h : History creator st) : Installed creator st := by
  induction h with
  | deployed => exact genesisInstalled _ _ _
  | call _ i env gas ih => exact (ih.step i env gas).2.1
  | refresh _ same ih => exact ih.refresh same

end FormalEVM.Upgrade
