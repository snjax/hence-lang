import FormalEVM.Upgrade.Second.Dispatch

namespace FormalEVM.Upgrade.Second
open EVM World.Examples.Quota
set_option maxRecDepth 5000

variable {i : Input} {e : Storage.Env} {st : Storage.State} {m : Method}
  {creator : World.Address} {s : DSL.State}

def Correct (i : Input) (e : Storage.Env) (st : Storage.State)
    (s : DSL.State) (m : Method) : Prop :=
  ∃ out t, protocol.admits (method m).name (context m i e s) [] out t ∧
    ReceiptFor code i e st s m out t

private theorem returned (i : Input) (e : Storage.Env) (st : Storage.State) (n : Nat) :
    Storage.step code i e ⟨76,[0,32],write 32 n⟩ st = .halt 0 false (write 32 n) := by
  apply Storage.step_halt
  change Action.halt (expand (write 32 n) 0 32) false (write 32 n) = _
  rw [expand,write_length]
  rfl

theorem viewReceipt (valid : protocol.invariant s) (rep : Represents st s)
    (hit : Matches .available i) (env : e.Valid) : Correct i e st s .available := by
  let a : World.Address := ⟨arg i 0,FitsAddress hit (.inr rfl)⟩
  have addr : read 32 (i.data.drop 4) = a.val := rfl
  have start : Storage.Plain code i e {} st 98 ⟨54,[],[]⟩ st := by
    have p := locate i e st
    rw [(dispatch_iff _ _).mpr ⟨hit,.inl rfl⟩] at p
    exact p
  have p := Storage.join start (Paths.readKey _ _ _)
  rw [addr,ceiling a] at p
  have q := Storage.join p (Storage.loadStep rfl (by simp))
  have r := Storage.join q (Paths.readCounter _ _ _ _ _)
  rw [spent a] at r
  have t := Storage.join r (Storage.loadStep rfl (by simp))
  have final := Storage.join t (Paths.readValue _ _ _ _ _)
  have hi : st.current (slot (.ceiling a)).val = s (limit a.val) := rep.atCell (.ceiling a)
  have lo : (st.touch (slot (.ceiling a)).val).current (slot (.spent a)).val =
      s (used a.val) := rep.atCell (.spent a)
  rw [hi,lo,availableWord valid a] at final
  have value := (invariant.mp valid).2.1 _ a.isLt
  have fit : s (limit a.val) - s (used a.val) < modulus := by unfold modulus; omega
  have realizes : (viewPlan s a.val).realizes protocol s s :=
    ⟨fun _ => ⟨Nat.zero_le _,rfl⟩,valid⟩
  have stop := Storage.stop final (returned _ _ _ _)
  exact ⟨_,_,admit env valid (viewExec valid e hit) realizes,
    .commit (post := (st.touch (slot (.ceiling a)).val).touch (slot (.spent a)).val)
      fit (Nat.le_refl _) ⟨rep.valid,rep.model⟩ rfl (fun _ _ => rfl) stop⟩

theorem spendReceipt (valid : protocol.invariant s) (rep : Represents st s)
    (second : s version = 2) (hit : Matches .consume i) (env : e.Valid) : Correct i e st s .consume := by
  let a : World.Address := ⟨e.caller,env.1⟩
  have q : Storage.Plain code i e {} st 105 ⟨86,[],[]⟩ st := by
    have p := locate i e st
    rw [(dispatch_iff _ _).mpr ⟨hit,.inr rfl⟩] at p
    exact p
  have spec := spendExec s e i
  have t := Storage.join q (Paths.spendKey _ _ _)
  have key : (2 + ((e.caller+e.caller) % modulus)) % modulus =
      (slot (.ceiling a)).val := ceiling a
  rw [key] at t
  have v := Storage.join t (Storage.loadStep rfl (by simp))
  have u := Storage.join v (Paths.spendCounter _ _ _ _ _)
  rw [spent a] at u
  have w := Storage.join u (Storage.loadStep rfl (by simp))
  have guard := Storage.join w (Paths.spendFits _ _ _ _ _ _)
  have hi : st.current (slot (.ceiling a)).val =
      s (limit e.caller) := rep.atCell (.ceiling a)
  have lo : (st.touch (slot (.ceiling a)).val).current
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
      let prev := (st.touch (slot (.ceiling a)).val).touch (slot (.spent a)).val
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
    (second : s version = 2) (hit : Matches m i) (env : e.Valid) : Correct i e st s m := by
  have valid := (history reach).1
  cases m with
  | setLimit =>
    obtain ⟨_,run⟩ := inactive ⟨fun h => (by cases (unique h hit)), fun h => (by cases (unique h hit))⟩ e st
    have spec := setExec s e hit
    simp only [setPlan,second,show (2 = 1) = False by decide,and_false,false_and,↓reduceIte] at spec
    exact ⟨_,s,admit env valid spec rfl,.revert run⟩
  | upgrade =>
    obtain ⟨_,run⟩ := inactive ⟨fun h => (by cases (unique h hit)), fun h => (by cases (unique h hit))⟩ e st
    have spec := upgrade_exact (c := context .upgrade i e s) valid
      (by simp [context, DSL.Ty.fits,env.1]) []
    refine ⟨denied.toOutcome,s,(spec _ _).mpr ?_,.revert run⟩
    simp [context,show args .upgrade i = [] by rfl,plan,second]
  | consume => exact spendReceipt valid rep second hit env
  | available => exact viewReceipt valid rep hit env

end FormalEVM.Upgrade.Second
