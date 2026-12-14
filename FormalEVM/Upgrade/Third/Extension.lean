import FormalEVM.Upgrade.Third.Methods

namespace FormalEVM.Upgrade.Third
open EVM World.Examples.Quota
set_option maxRecDepth 5000

variable {creator : World.Address} {s : DSL.State} {b : Bool}
  {i : Input} {e : Storage.Env} {st : Storage.State} {r : Request}

theorem packed (rep : Represents st (encode b s)) :
    st.current 1 = if b then 2^160 + s admin else s admin := by
  exact (rep.atCell .administrator).trans (by cases b <;> rfl)

theorem auth (rep : Represents st (encode b s)) (env : e.Valid) :
    (e.caller ^^^ st.current 1) = 0 ↔ b = false ∧ e.caller = s admin := by
  rw [Proof.xor_zero,packed rep]
  have bound := env.1
  cases b <;> simp <;> omega

private theorem mark (ok : e.caller = s admin) (bound : s admin < 2^160) :
    ((if 160 < 256 then (1 <<< 160) % modulus else 0) + e.caller) % modulus =
      2^160 + s admin := by
  rw [ok]
  exact Nat.mod_eq_of_lt (show 2^160 + s admin < modulus by unfold modulus; omega)

theorem rebaseProfile (h : Valid creator s b) (rep : Represents st (encode b s))
    (active : s version = 2) (hit : Hits .rebase i) (env : e.Valid) :
    Profile code creator s b i e st .rebase := by
  have p : Storage.Plain code i e {} st 84 ⟨167,[1],[]⟩ st := located hit trivial e st
  have q := Storage.join p (Storage.loadStep rfl (by simp))
  have guard := Storage.join q (Paths.rebaseCheck _ _ _ _)
  rw [((rebase_iff _).mp hit).1,Nat.zero_or] at guard
  by_cases yes : b = false ∧ e.caller = s admin
  · rw [ite_eq_left ((auth rep env).mpr yes)] at guard
    obtain ⟨rfl,ok⟩ := yes
    have valid := (history h.reach).1
    have bound := (invariant.mp valid).1
    have ready := Storage.join guard (Paths.rebaseMark _ _ _)
    rw [mark ok bound] at ready
    cases w : e.static
    · let post := (st.touch 1).store e 1 (2^160 + s admin)
      have touched : Represents (st.touch 1) s := ⟨rep.valid,rep.model⟩
      have fit : 2^160 + s admin < modulus := by unfold modulus; omega
      have model : Represents post (encode true s) :=
        touched.write e .administrator _ fit
      refine .allow (post := post) enough
        ⟨hit,⟨active,rfl,ok,w⟩,⟨rebaseV3 valid env active ok w,migratedInvariant valid⟩,
          ⟨h.reach,fun _ => active⟩,model,rfl,?_⟩ (written ready rfl rfl w)
      intro k ne
      exact Storage.State.store_other (st.touch 1) e (fun same => ne (congrArg some same))
    · exact .readonly (by simp [Permitted,w]) (noWrite ready rfl w)
  · rw [ite_eq_right (fun eq => yes ((auth rep env).mp eq))] at guard
    exact .revert (fun ok => yes ⟨ok.2.1,ok.2.2.1⟩) (rejected (by simp) guard)

theorem enabled (valid : protocol.invariant s) (rep : Represents st (encode b s)) :
    (st.current 1 >>> 160) = 0 ↔ b = false := by
  have bound := (invariant.mp valid).1
  rw [packed rep,Nat.shiftRight_eq_div_pow]
  cases b
  · simp [Nat.div_eq_of_lt bound]
  · simp only [↓reduceIte,Bool.true_eq_false,iff_false]
    exact Nat.ne_of_gt (Nat.div_pos (Nat.le_add_right _ _) (by decide))

private theorem reportKey (a : World.Address) :
    ((3 + ((a.val + a.val) % modulus)) % modulus) = (slot (.spent a)).val := by
  have lo := a.isLt
  rw [Nat.mod_eq_of_lt (show a.val+a.val < modulus by unfold modulus; omega),
    Nat.mod_eq_of_lt (show 3 + (a.val+a.val) < modulus by unfold modulus; omega)]
  simp [slot,Nat.two_mul]

private theorem returned (i : Input) (e : Storage.Env) (st : Storage.State) (n : Nat) :
    Storage.step code i e ⟨162,[0,32],write 32 n⟩ st = .halt 0 false (write 32 n) := by
  apply Storage.step_halt
  change Action.halt (expand (write 32 n) 0 32) false (write 32 n) = _
  rw [expand,write_length]
  rfl

theorem reportProfile (h : Valid creator s b) (rep : Represents st (encode b s))
    (hit : Hits .report i) (env : e.Valid) : Profile code creator s b i e st .report := by
  have p : Storage.Plain code i e {} st 137 ⟨140,[1,arg i 0],[]⟩ st := located hit trivial e st
  have q := Storage.join p (Storage.loadStep rfl (by simp))
  have guard := Storage.join q (Paths.reportCheck _ _ _ _ _)
  have valid := (history h.reach).1
  cases b
  · rw [ite_eq_left ((enabled valid rep).mpr rfl)] at guard
    exact .revert (by simp [Permitted]) (rejected (by simp) guard)
  · rw [ite_eq_right (fun eq => Bool.noConfusion ((enabled valid rep).mp eq))] at guard
    let a : World.Address := ⟨arg i 0,((report_iff _).mp hit).2.2.2⟩
    have key := Storage.join guard (Paths.reportKey _ _ _ _)
    rw [reportKey a] at key
    have load := Storage.join key (Storage.loadStep rfl (by simp))
    have finish := Storage.join load (Paths.reportValue _ _ _ _)
    have lo : (st.touch 1).current (slot (.spent a)).val = s (used a.val) :=
      (rep.atCell (.spent a)).trans (encode_used true s a.val)
    have cap := (invariant.mp valid).2.1 _ a.isLt
    have usedBound := (invariant.mp valid).2.2.1 _ a.isLt
    have fit : s (used a.val)*1000 < modulus := by unfold modulus; omega
    rw [lo,Nat.mul_comm 1000,Nat.mod_eq_of_lt fit,write_length] at finish
    exact .allow (post := (st.touch 1).touch (slot (.spent a)).val) (Nat.le_refl _)
      ⟨hit,rfl,reportV3 valid env a.isLt,h,⟨rep.valid,rep.model⟩,rfl,fun _ _ => rfl⟩
      (Storage.stop finish (returned _ _ _ _))

theorem profile (h : Valid creator s b) (rep : Represents st (encode b s))
    (hit : Hits r i) (env : e.Valid) :
    Profile (imageFor s) creator s b i e st r := by
  rcases h.versions with one | two
  · cases r with
    | legacy m => exact legacyProfile h rep hit env
    | _ =>
      rw [imageFor,ite_eq_left one]
      obtain ⟨cost,run⟩ := Upgrade.malformed (i := i)
        (fun _ hm => by cases unique (legacy_iff.mpr hm) hit) e st
      exact .revert (by simp [Permitted,one,h.first one]) run
  · cases r with
    | legacy m => exact legacyProfile h rep hit env
    | rebase =>
      rw [imageFor,ite_eq_right (by omega)]
      exact rebaseProfile h rep two hit env
    | report =>
      rw [imageFor,ite_eq_right (by omega)]
      exact reportProfile h rep hit env

theorem malformed (bad : ∀ r, ¬Hits r i) (s : DSL.State) (e : Storage.Env) (st : Storage.State) :
    ∃ cost, ∀ gas, Storage.run (imageFor s) i e gas st =
      if gas < cost then (.exception,st) else (.done true [] (gas-cost),st) := by
  unfold imageFor
  split
  · exact Upgrade.malformed (fun m => bad (.legacy m)) e st
  · exact inactive (fun r h => False.elim (bad _ h)) e st

end FormalEVM.Upgrade.Third
