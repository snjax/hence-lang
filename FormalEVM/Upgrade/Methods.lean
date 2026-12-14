import FormalEVM.Upgrade.Migrate
import FormalEVM.Upgrade.Model

namespace FormalEVM.Upgrade
open EVM World.Examples.Quota
set_option maxRecDepth 5000

variable {i : Input} {e : Storage.Env} {st : Storage.State} {m : Method}
  {creator : World.Address} {s : DSL.State}

def Correct (i : Input) (e : Storage.Env) (st : Storage.State)
    (s : DSL.State) (m : Method) : Prop :=
  ∃ out t, protocol.admits (method m).name (context m i e s) [] out t ∧
    Receipt i e st s m out t

private theorem returned (i : Input) (e : Storage.Env) (st : Storage.State) (n : Nat) :
    Storage.step code i e ⟨148,[0,32],write 32 n⟩ st = .halt 0 false (write 32 n) := by
  apply Storage.step_halt
  change Action.halt (expand (write 32 n) 0 32) false (write 32 n) = _
  rw [expand,write_length]
  rfl

theorem viewReceipt (valid : protocol.invariant s) (rep : Represents st s)
    (hit : Matches .available i) (env : e.Valid) : Correct i e st s .available := by
  let a : World.Address := ⟨arg i 0,FitsAddress hit (.inr rfl)⟩
  have addr : read 32 (i.data.drop 4) = a.val := rfl
  have start : Storage.Plain code i e {} st 90 ⟨131,[arg i 0],[]⟩ st := located e st hit
  have p := Storage.join start (Paths.readKey _ _ _ _)
  rw [ceiling a,spent a] at p
  have q := Storage.join p (Storage.loadStep rfl (by simp))
  have r := Storage.join q (Paths.readCounter _ _ _ _ _)
  have t := Storage.join r (Storage.loadStep rfl (by simp))
  have final := Storage.join t (Paths.readValue _ _ _ _ _)
  have hi : (st.touch (slot (.spent a)).val).current (slot (.ceiling a)).val = s (limit a.val) := rep.atCell (.ceiling a)
  have lo : st.current (slot (.spent a)).val =
      s (used a.val) := rep.atCell (.spent a)
  rw [hi,lo,availableWord valid a,write_length] at final
  have value := (invariant.mp valid).2.1 _ a.isLt
  have fit : s (limit a.val) - s (used a.val) < modulus := by unfold modulus; omega
  have realizes : (viewPlan s a.val).realizes protocol s s :=
    ⟨fun _ => ⟨Nat.zero_le _,rfl⟩,valid⟩
  have stop := Storage.stop final (returned _ _ _ _)
  exact ⟨_,_,admit env valid (viewExec valid e hit) realizes,
    .commit (post := (st.touch (slot (.spent a)).val).touch (slot (.ceiling a)).val)
      fit (Nat.le_refl _) ⟨rep.valid,rep.model⟩ rfl (fun _ _ => rfl) stop⟩

theorem setReceipt (reach : Reachable creator s) (rep : Represents st s)
    (hit : Matches .setLimit i) (env : e.Valid) : Correct i e st s .setLimit := by
  let a : World.Address := ⟨arg i 0,FitsAddress hit (.inl rfl)⟩
  have addr : read 32 (i.data.drop 4) = a.val := rfl
  have amount : read 32 (i.data.drop 36) = arg i 1 := rfl
  have start : Storage.Plain code i e {} st 109 ⟨169,[],[]⟩ st := located e st hit
  have r := Storage.join start (Paths.limitAdmin _ _ _)
  have p := Storage.join r (Storage.loadStep rfl (by simp))
  have q := Storage.join p (Paths.limitAuth _ _ _ _)
  have t := Storage.join q (Storage.loadStep rfl (by simp))
  have guard := Storage.join t (Paths.limitCheck _ _ _ _ _)
  have cap : read 10 (code.drop 181) = 10^24 := by decide +kernel
  have check :
      (flag (arg i 1 > 10^24) ||| ((1 ^^^ (st.touch 1).current 0) |||
        (e.caller ^^^ st.current 1))) = 0 ↔
      e.caller = s admin ∧ s version = 1 ∧ arg i 1 ≤ 10^24 := by
    rw [Nat.or_eq_zero_iff, Proof.flag_zero, authCheck reach rep, (history reach).2.1]
    exact ⟨fun h => ⟨h.2.1,h.2.2,Nat.le_of_not_gt h.1⟩, fun h => ⟨Nat.not_lt.mpr h.2.2,h.1,h.2.1⟩⟩
  simp only [cap,amount,check] at guard
  have spec := setExec s e hit
  unfold setPlan at spec
  split at spec
  next ok =>
    rw [ite_eq_left ok] at guard
    have ready := Storage.join guard (Paths.limitWrite _ _ _)
    rw [addr,ceiling a,amount] at ready
    cases w : e.static with
    | true =>
      rw [ite_eq_left w] at spec
      exact ⟨_,s,admit env (history reach).1 spec rfl,.readonly w (noWrite ready rfl w)⟩
    | false =>
      rw [ite_eq_right (by simp [w])] at spec
      have legal := setInvariant reach ok.2.1 ok.2.2 a.val
      have old : Represents (checked st) s := ⟨rep.valid,rep.model⟩
      have post := old.write e (.ceiling a) (arg i 1) (arg_lt i 1)
      refine ⟨_,_,admit env (history reach).1 spec ⟨setEquations _ _ _,legal⟩,
        .commit (v := 0) (by decide) enough post rfl ?_ (written ready rfl rfl w)⟩
      intro k neq
      exact Storage.State.store_other (checked st) e (fun h => neq (congrArg some h))
  next bad =>
    rw [ite_eq_right bad] at guard
    exact ⟨_,s,admit env (history reach).1 spec rfl,.revert (rejected (by simp) guard)⟩

theorem spendReceipt (valid : protocol.invariant s) (rep : Represents st s)
    (hit : Matches .consume i) (env : e.Valid) : Correct i e st s .consume := by
  let a : World.Address := ⟨e.caller,env.1⟩
  have tag : st.current 0 = s version := rep.atCell .tag
  have start : Storage.Plain code i e {} st 122 ⟨53,[],[]⟩ st := located e st hit
  have r := Storage.join start (Paths.spendTag _ _ _)
  have p := Storage.join r (Storage.loadStep rfl (by simp))
  have q := Storage.join p (Paths.spendCheck _ _ _ _)
  simp only [Proof.xor_zero,tag,show (2 = s version) = (s version = 2) from propext eq_comm] at q
  have spec := spendExec s e i
  by_cases second : s version = 2
  case neg =>
    rw [ite_eq_right second] at q
    simp only [spendPlan,second,false_and,↓reduceIte] at spec
    exact ⟨_,s,admit env valid spec rfl,.revert (rejected (by simp) q)⟩
  rw [ite_eq_left second] at q
  have t := Storage.join q (Paths.spendKey _ _ _)
  have key : (2 + ((e.caller+e.caller) % modulus)) % modulus =
      (slot (.ceiling a)).val := ceiling a
  rw [key] at t
  have v := Storage.join t (Storage.loadStep rfl (by simp))
  have u := Storage.join v (Paths.spendCounter _ _ _ _ _)
  rw [spent a] at u
  have w := Storage.join u (Storage.loadStep rfl (by simp))
  have guard := Storage.join w (Paths.spendFits _ _ _ _ _ _)
  have hi : (st.touch 0).current (slot (.ceiling a)).val =
      s (limit e.caller) := rep.atCell (.ceiling a)
  have lo : ((st.touch 0).touch (slot (.ceiling a)).val).current
      (slot (.spent a)).val = s (used e.caller) := rep.atCell (.spent a)
  have exactSub : (s (limit e.caller) + modulus - s (used e.caller)) % modulus =
      s (limit e.caller) - s (used e.caller) := availableWord valid a
  have amount : read 32 (i.data.drop 4) = arg i 0 := rfl
  rw [hi,lo,exactSub,amount] at guard
  have diff := (invariant.mp valid).2.2.1 _ env.1
  have cap := (invariant.mp valid).2.1 _ env.1
  simp only [spendPlan,second,true_and] at spec
  split at spec
  next ok =>
    rw [ite_eq_right (by omega)] at guard
    have ready := Storage.join guard (Paths.spendWrite _ _ _ _ _)
    have fit : s (used e.caller) + arg i 0 < modulus := by unfold modulus; omega
    rw [amount,Nat.add_comm (arg i 0),Nat.mod_eq_of_lt fit] at ready
    cases mode : e.static with
    | true =>
      rw [ite_eq_left mode] at spec
      exact ⟨_,s,admit env valid spec rfl,.readonly mode (noWrite ready rfl mode)⟩
    | false =>
      rw [ite_eq_right (by simp [mode])] at spec
      have legal := spendInvariant valid ok
      let prev := ((st.touch 0).touch (slot (.ceiling a)).val).touch (slot (.spent a)).val
      have old : Represents prev s := ⟨rep.valid,rep.model⟩
      have post := old.write e (.spent a) _ fit
      refine ⟨_,_,admit env valid spec ⟨spendEquations _ _ _,legal⟩,
        .commit (v := 0) (by decide) enough post rfl ?_ (written ready rfl rfl mode)⟩
      intro k neq
      exact Storage.State.store_other prev e (fun h => neq (congrArg some h))
  next bad =>
    rw [ite_eq_left (by omega)] at guard
    exact ⟨_,s,admit env valid spec rfl,.revert (rejected (by simp) guard)⟩

theorem methods (reach : Reachable creator s) (rep : Represents st s)
    (hit : Matches m i) (env : e.Valid) : Correct i e st s m := by
  cases m with
  | setLimit => exact setReceipt reach rep hit env
  | upgrade => exact upgradeReceipt reach rep hit env
  | consume => exact spendReceipt (history reach).1 rep hit env
  | available => exact viewReceipt (history reach).1 rep hit env

end FormalEVM.Upgrade
