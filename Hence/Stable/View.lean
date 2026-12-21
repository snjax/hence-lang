import Hence.Stable.ViewPaths
import Hence.Stable.Entry
import Hence.Stable.Storage

namespace Hence.Stable.View
open EVM DSL.Examples.Stable
set_option maxRecDepth 12000
attribute [local irreducible] arg

inductive Query where
  | reserves | adminFees | totalShares
  deriving DecidableEq

def Query.method : Query → Method
  | .reserves => .reserves
  | .adminFees => .adminFees
  | .totalShares => .totalShares

def Query.value (q : Query) (i : Input) (s : DSL.State) :=
  match q with
  | .reserves => s (reserve (arg i 4))
  | .adminFees => s (treasury (arg i 4))
  | .totalShares => s (.scalar "shares")

def price (st : Storage.State) (key : Nat) := Storage.sloadCost (st.warm key)

def Query.cost (q : Query) (i : Input) (st : Storage.State) :=
  match q with
  | .reserves => price st (arg i 4) + 23 + 14
  | .adminFees => price st (arg i 4) + 17 + 14
  | .totalShares => 5 + price st totalKey + 12 + 14

def Query.after (q : Query) (i : Input) (st : Storage.State) :=
  match q with
  | .reserves | .adminFees => st.touch (arg i 4)
  | .totalShares => st.touch totalKey

def reply (n : Nat) : Frame := ⟨151,[0,32],write 32 n⟩

variable {st : Storage.State} {s : DSL.State} {i : Input} {q : Query}

theorem addr (ok : Decodes q.method i) (h : hasAddress q.method) : arg i 4 < 2^160 := by
  have small := (clean_iff _ _).mp ok.2.2 h
  rwa [Nat.shiftRight_eq_div_pow,Nat.div_eq_zero_iff_lt (by decide)] at small

theorem fits (rep : StorageRep st s) (ok : Decodes q.method i) :
    (Stable.method q.method).output.fits (q.value i s) = true := by
  cases q with
  | reserves =>
    exact decide_eq_true (Nat.lt_trans (rep.balance _ (addr ok (.inl rfl))) (by decide : 2^128 < 2^256))
  | adminFees =>
    exact decide_eq_true (Nat.lt_trans (rep.fees _ (addr ok (.inr rfl))) (by decide : 2^128 < 2^256))
  | totalShares => exact decide_eq_true (Nat.lt_trans rep.shares (by decide : 2^96 < 2^256))

theorem reads (e : Storage.Env) (rep : StorageRep st s) (ok : Decodes q.method i) :
    Storage.Plain code i e (body i q.method) st (q.cost i st)
        (reply (q.value i s)) (q.after i st) := by
  cases q with
  | reserves =>
    have a := addr ok (.inl rfl)
    have load : Storage.Plain code i e ⟨115,[arg i 4],[]⟩ st (price st (arg i 4))
        ⟨116,[st.current (arg i 4)],[]⟩ (st.touch (arg i 4)) := Storage.loadStep rfl (by simp)
    have part := Storage.join load (low i e _ _)
    rw [ite_eq_left (by decide),rep.coin _ a,V1.unpackLow _ (rep.balance _ a)] at part
    exact Storage.join part (respond i e _ _)
  | adminFees =>
    have a := addr ok (.inr rfl)
    have load : Storage.Plain code i e ⟨83,[arg i 4],[]⟩ st (price st (arg i 4))
        ⟨84,[st.current (arg i 4)],[]⟩ (st.touch (arg i 4)) := Storage.loadStep rfl (by simp)
    have part := Storage.join load (high i e _ _)
    rw [rep.coin _ a,V1.unpackHigh _ (rep.balance _ a)] at part
    exact Storage.join part (respond i e _ _)
  | totalShares =>
    have load : Storage.Plain code i e ⟨138,[totalKey],[]⟩ st (price st totalKey)
        ⟨139,[st.current totalKey],[]⟩ (st.touch totalKey) := Storage.loadStep rfl (by simp)
    have part := Storage.join (Storage.join (supply i e st) load) (issued i e _ _)
    rw [ite_eq_left (by decide),rep.issued,unpackSupply _ rep.shares] at part
    exact Storage.join part (respond i e _ _)

theorem last (i : Input) (n : Nat) :
    step code i (reply n) = .halt 0 false (write 32 n) := by
  change Action.halt (expand (write 32 n) 0 32) false (slice (write 32 n) 0 32) = _
  simp [expand,slice,List.take_of_length_le]

end Hence.Stable.View
