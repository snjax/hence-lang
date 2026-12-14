import FormalEVM.V1.ViewPaths
import FormalEVM.V1.Entry
import FormalEVM.V1.QuoteMath
import FormalEVM.V1.Model

namespace FormalEVM.V1
open EVM
set_option maxRecDepth 12000

structure StorageRep (st : Storage.State) (s : DSL.State) : Prop where
  reserves : st.current 0 = packedReserves (s (.scalar "reserveA")) (s (.scalar "reserveB"))
  issued : st.current 1 = packedReserves (s (.scalar "shares")) (s (.scalar "initialB"))
  units (who : Nat) : s (.field "units" who) =
    if st.current 2 = who then s (.scalar "shares") else 0
  a : s (.scalar "reserveA") < 2^128
  b : s (.scalar "reserveB") < 2^128
  shares : s (.scalar "shares") < 2^128
  initialB : s (.scalar "initialB") < 2^128
  owner : st.current 2 < 2^160

theorem emptyStorage (st : Storage.State) (empty : ∀ k, st.current k = 0) :
    StorageRep st DSL.empty := by
  constructor <;> simp [empty,DSL.empty,packedReserves]

namespace View

inductive Query where
  | a | b | shares | units
  deriving DecidableEq

def Query.method : Query → Method
  | .a => .reservesA
  | .b => .reservesB
  | .shares => .totalShares
  | .units => .balanceOf

def Query.value (q : Query) (i : Input) (s : DSL.State) :=
  match q with
  | .a => s (.scalar "reserveA")
  | .b => s (.scalar "reserveB")
  | .shares => s (.scalar "shares")
  | .units => s (.field "units" (arg i 4))

def price (st : Storage.State) (slot : Nat) := Storage.sloadCost (st.warm slot)

def shareCost (st : Storage.State) := 4 + price st 1 + 25

def Query.cost (q : Query) (i : Input) (st : Storage.State) :=
  match q with
  | .a => 2 + price st 0 + 12 + 14
  | .b => 2 + price st 0 + 17 + 14
  | .shares => shareCost st
  | .units => 3 + price st 2 + 16 +
      if st.current 2 = arg i 4 then shareCost (st.touch 2) else 13 + 14

def Query.after (q : Query) (i : Input) (st : Storage.State) :=
  match q with
  | .a | .b => st.touch 0
  | .shares => st.touch 1
  | .units => if st.current 2 = arg i 4 then (st.touch 2).touch 1 else st.touch 2

def reply (pc n : Nat) : Frame := ⟨pc,[0,32],write 32 n⟩

variable {st : Storage.State} {s : DSL.State} (i : Input) (e : Storage.Env)

theorem readA (rep : StorageRep st s) :
    Storage.Plain code i e ⟨152,[],[]⟩ st (2 + price st 0 + 12 + 14)
      (reply 166 (s (.scalar "reserveA"))) (st.touch 0) := by
  have load : Storage.Plain code i e ⟨153,[0],[]⟩ st (price st 0)
      ⟨154,[st.current 0],[]⟩ (st.touch 0) := Storage.loadStep rfl (by simp)
  have part := low i e (st.touch 0) (st.current 0)
  rw [ite_eq_left (by decide),rep.reserves,unpackLow _ rep.a] at part
  rw [rep.reserves] at load
  exact Storage.join (Storage.join (Storage.join (first i e st) load) part) (respond i e _ _)

theorem readB (rep : StorageRep st s) :
    Storage.Plain code i e ⟨134,[],[]⟩ st (2 + price st 0 + 17 + 14)
      (reply 166 (s (.scalar "reserveB"))) (st.touch 0) := by
  have load : Storage.Plain code i e ⟨135,[0],[]⟩ st (price st 0)
      ⟨136,[st.current 0],[]⟩ (st.touch 0) := Storage.loadStep rfl (by simp)
  have part := high i e (st.touch 0) (st.current 0)
  rw [rep.reserves,unpackHigh _ rep.a] at part
  rw [rep.reserves] at load
  exact Storage.join (Storage.join (Storage.join (second i e st) load) part) (respond i e _ _)

theorem readShares (rep : StorageRep st s) :
    Storage.Plain code i e ⟨108,[],[]⟩ st (shareCost st)
      (reply 123 (s (.scalar "shares"))) (st.touch 1) := by
  have load : Storage.Plain code i e ⟨111,[1],[]⟩ st (price st 1)
      ⟨112,[st.current 1],[]⟩ (st.touch 1) := Storage.loadStep rfl (by simp)
  have part := issued i e (st.touch 1) (st.current 1)
  rw [ite_eq_left (by decide),rep.issued,unpackLow _ rep.shares] at part
  rw [rep.issued] at load
  exact Storage.join (Storage.join (supply i e st) load) part

theorem readUnits (rep : StorageRep st s) :
    ∃ pc, (pc = 123 ∨ pc = 166) ∧
      Storage.Plain code i e ⟨87,[arg i 4],[]⟩ st (Query.units.cost i st)
        (reply pc (s (.field "units" (arg i 4)))) (Query.units.after i st) := by
  have load : Storage.Plain code i e ⟨89,[2,arg i 4],[]⟩ st (price st 2)
      ⟨90,[st.current 2,arg i 4],[]⟩ (st.touch 2) := Storage.loadStep rfl (by simp)
  have path := Storage.join (Storage.join (lp i e st (arg i 4)) load)
    (compare i e (st.touch 2) (st.current 2) (arg i 4))
  unfold Query.cost Query.after
  rw [rep.units]
  by_cases h : st.current 2 = arg i 4
  · rw [ite_eq_left h] at path
    simp only [ite_eq_left h]
    exact ⟨123,.inl rfl,Storage.join path (readShares (st := st.touch 2) (s := s) i e
      ⟨rep.reserves,rep.issued,rep.units,rep.a,rep.b,rep.shares,rep.initialB,rep.owner⟩)⟩
  · rw [ite_eq_right h] at path
    simp only [ite_eq_right h]
    exact ⟨166,.inr rfl,Storage.join path
      (Storage.join (zero i e (st.touch 2)) (respond i e _ _))⟩

theorem reads (rep : StorageRep st s) (q : Query) :
    ∃ pc, (pc = 123 ∨ pc = 166) ∧
      Storage.Plain code i e (body i q.method) st (q.cost i st)
        (reply pc (q.value i s)) (q.after i st) := by
  cases q with
  | a => exact ⟨166,.inr rfl,readA i e rep⟩
  | b => exact ⟨166,.inr rfl,readB i e rep⟩
  | shares => exact ⟨123,.inl rfl,readShares i e rep⟩
  | units => exact readUnits i e rep

theorem last (n pc : Nat) (pos : pc = 123 ∨ pc = 166) :
    step code i (reply pc n) = .halt 0 false (write 32 n) := by
  rcases pos with rfl|rfl
  all_goals
    change Action.halt (expand (write 32 n) 0 32) false (slice (write 32 n) 0 32) = _
    simp [expand,slice,List.take_of_length_le]

end View
end FormalEVM.V1
