import Slots

namespace FormalEVM.Bridge.Slots
open Ethereum (State UInt256 Account)
open FormalEVM.EVM

/-- Frame conditions not visible through the single-owner storage interface. -/
structure Outside (s t : State) : Prop where
  env : t.executionEnv = s.executionEnv
  other : ∀ a, a ≠ s.executionEnv.codeOwner → t.accountMap.get? a = s.accountMap.get? a
  metadata : ∀ a b, s.accountMap.get? s.executionEnv.codeOwner = some a →
    t.accountMap.get? s.executionEnv.codeOwner = some b → {b with storage := a.storage} = a
  warm : ∀ a k, a ≠ s.executionEnv.codeOwner →
    t.substate.accessedStorageKeys.contains (a,k) = s.substate.accessedStorageKeys.contains (a,k)
  rest : {t.substate with accessedStorageKeys := s.substate.accessedStorageKeys
                          logSeries := s.substate.logSeries
                          refundBalance := s.substate.refundBalance} = s.substate

theorem Outside.same {s t : State} (h : Pure.Untouched s t) : Outside s t := by
  refine ⟨h.env,fun _ _ => by rw [h.accounts],?_,fun _ _ _ => by rw [h.substate],?_⟩
  · intro a b ha hb
    rw [h.accounts,ha] at hb
    rw [Option.some.inj hb]
  · rw [h.substate]

theorem Outside.trans {s t u : State} (h : Outside s t) (ht : ∃ a,
    t.accountMap.get? t.executionEnv.codeOwner = some a) (g : Outside t u) : Outside s u := by
  refine ⟨g.env.trans h.env,?_,?_,?_,?_⟩
  · intro a neq
    exact (g.other a (by rw [h.env]; exact neq)).trans (h.other a neq)
  · rintro a b ha hb
    obtain ⟨c,hc⟩ := ht
    have eq := g.metadata c b hc (by rw [h.env]; exact hb)
    rw [h.env] at hc
    exact (congrArg (fun x : Account => {x with storage := a.storage}) eq).trans (h.metadata a c ha hc)
  · intro a k neq
    exact (g.warm a k (by rw [h.env]; exact neq)).trans (h.warm a k neq)
  · exact (congrArg (fun x : Ethereum.Substate =>
      { x with accessedStorageKeys := s.substate.accessedStorageKeys
               logSeries := s.substate.logSeries
               refundBalance := s.substate.refundBalance }) g.rest).trans h.rest

def touch (s : State) (k : UInt256) : State :=
  {s with substate.accessedStorageKeys :=
    s.substate.accessedStorageKeys.insert (s.executionEnv.codeOwner,k)}

def changed (a : Account) (k v : UInt256) : Account :=
  if v == default then {a with storage := a.storage.erase k}
  else {a with storage := a.storage.insert k v}

def store (s : State) (k v : UInt256) : State :=
  let a := s.accountMap.get! s.executionEnv.codeOwner
  let delta := adjustment (s.originalStorage s.executionEnv.codeOwner k) (a.storage.getD k ⟨0⟩) v
  {touch s k with
    accountMap := s.accountMap.insert s.executionEnv.codeOwner (changed a k v)
    substate.refundBalance := adjust s.substate.refundBalance delta}

variable {s t : State} {st : Storage.State}

theorem inserted (a : Ethereum.AccountAddress) (x k : UInt256)
    (m : Std.ExtTreeSet _ Ethereum.Substate.storageKeysCmp) :
    (m.insert (a,k)).contains (a,x) = if x.toNat = k.toNat then true else m.contains (a,x) := by
  rw [Std.ExtTreeSet.contains_insert]
  by_cases h : k = x
  · subst k; simp [Std.ReflCmp.compare_self]
  · have neq : Ethereum.Substate.storageKeysCmp (a,k) (a,x) ≠ .eq :=
      fun e => h (congrArg Prod.snd (Std.LawfulEqCmp.eq_of_compare e))
    rw [ite_eq_right (mt (Word.eq_nat x k).mpr (Ne.symm h)),beq_eq_false_iff_ne.mpr neq]
    rfl

theorem touchOutside (s : State) (k : UInt256) : Outside s (touch s k) := by
  refine ⟨rfl,fun _ _ => rfl,?_,?_,rfl⟩
  · intro a b ha hb
    change s.accountMap.get? _ = _ at hb
    rw [ha] at hb
    rw [Option.some.inj hb]
  · intro a x ne
    have neq : Ethereum.Substate.storageKeysCmp (s.executionEnv.codeOwner,k) (a,x) ≠ .eq :=
      fun e => ne (congrArg Prod.fst (Std.LawfulEqCmp.eq_of_compare e)).symm
    simp only [touch, Std.ExtTreeSet.contains_insert, beq_eq_false_iff_ne.mpr neq, Bool.false_or]

theorem setOwner (s : State) (k v : UInt256) :
    (store s k v).accountMap.get? (store s k v).executionEnv.codeOwner =
      some (changed (s.accountMap.get! s.executionEnv.codeOwner) k v) :=
  Std.ExtTreeMap.getElem?_insert_self

theorem storeOutside (s : State) (k v : UInt256) : Outside s (store s k v) := by
  refine ⟨rfl,?_,?_,(touchOutside s k).warm,rfl⟩
  · intro a neq
    simp only [store,Std.ExtTreeMap.get?_eq_getElem?,Std.ExtTreeMap.getElem?_insert]
    rw [ite_eq_right (mt Std.LawfulEqCmp.eq_of_compare (Ne.symm neq))]
  · intro a b ha hb
    have same := setOwner s k v
    change (store s k v).accountMap.get? s.executionEnv.codeOwner = _ at same
    rw [same] at hb
    rw [← Option.some.inj hb,owner ha]
    unfold changed
    split <;> rfl

theorem Mirror.same (h : Mirror s st) (eq : Pure.Untouched s t) : Mirror t st := by
  refine ⟨?_,?_,?_,?_,?_⟩
  all_goals simp only [warm,eq.accounts,eq.env,eq.substate]
  · exact h.existsOwner
  · exact h.current
  · exact h.accessed
  · exact h.refund
  · exact h.logs

theorem Mirror.touch (h : Mirror s st) (k : UInt256) :
    Mirror (Slots.touch s k) (st.touch k.toNat) := by
  refine ⟨h.existsOwner,h.current,?_,h.refund,h.logs⟩
  intro x
  simp only [Storage.State.touch, h.accessed, warm, Slots.touch, inserted]

theorem updated (a : Account) (k v x : UInt256) :
    ((changed a k v).storage.getD x ⟨0⟩).toNat =
    if x.toNat = k.toNat then v.toNat else (a.storage.getD x ⟨0⟩).toNat := by
  unfold changed
  by_cases e : k = x
  · subst k
    split
    next h =>
      rw [beq_iff_eq] at h
      subst v
      simp only [Std.ExtTreeMap.getD_erase,Std.ReflCmp.compare_self,↓reduceIte]
      rfl
    · simp only [Std.ExtTreeMap.getD_insert,Std.ReflCmp.compare_self,↓reduceIte]
  · have neq := mt (Word.eq_nat x k).mpr (Ne.symm e)
    rw [ite_eq_right neq]
    split <;> simp only [Std.ExtTreeMap.getD_erase, Std.ExtTreeMap.getD_insert,
      Std.LawfulEqCmp.compare_eq_iff_eq, e, ↓reduceIte]

theorem Mirror.store (h : Mirror s st) (k v : UInt256) :
    Mirror (Slots.store s k v) (st.store (env s) k.toNat v.toNat) := by
  refine ⟨⟨_,setOwner s k v⟩,?_,(h.touch k).accessed,?_,h.logs⟩
  · intro x
    rw [owner (setOwner s k v),updated]
    simp only [Storage.State.store, h.current]
  · simp only [Slots.store, Storage.State.store,env,undo,delta,h.current]
    exact h.refund.adjusted _

end FormalEVM.Bridge.Slots
