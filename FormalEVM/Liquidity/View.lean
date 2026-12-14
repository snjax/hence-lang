import FormalEVM.Liquidity.ViewPaths
import FormalEVM.Liquidity.Entry
import FormalEVM.Liquidity.Layout
import FormalEVM.DSL.Examples.LiquidityLP

namespace FormalEVM.Liquidity
open EVM DSL.Examples.Liquidity
open FormalEVM.V1 (unpackLow unpackHigh)
set_option maxRecDepth 12000

structure Bounds (s : DSL.State) : Prop where
  valid : Valid s
  a : X s ≤ 10^24
  b : Y s ≤ 10^24
  shares : S s ≤ 10^36

theorem Bounds.low {s : DSL.State} (h : Bounds s) : X s < 2^128 :=
  Nat.lt_of_le_of_lt h.a (by decide)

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

def Query.cost (q : Query) (i : Input) (st : Storage.State) :=
  match q with
  | .a => 2 + price st 0 + 12 + 14
  | .b => 2 + price st 0 + 17 + 14
  | .shares => 3 + price st 1 + 11 + 14
  | .units => 6 + price st (slotOf (arg i 4)) + 11 + 14

def Query.after (q : Query) (i : Input) (st : Storage.State) :=
  match q with
  | .a | .b => st.touch 0
  | .shares => st.touch 1
  | .units => st.touch (slotOf (arg i 4))

def reply (pc n : Nat) : Frame := ⟨pc,[0,32],write 32 n⟩

variable {st : Storage.State} {s : DSL.State} (i : Input) (e : Storage.Env)

theorem readA (rep : Represents st s) (h : Bounds s) :
    Storage.Plain code i e ⟨138,[],[]⟩ st (2 + price st 0 + 12 + 14)
      (reply 152 (s (.scalar "reserveA"))) (st.touch 0) := by
  have load : Storage.Plain code i e ⟨139,[0],[]⟩ st (price st 0)
      ⟨140,[st.current 0],[]⟩ (st.touch 0) := Storage.loadStep rfl (by simp)
  have part := low i e (st.touch 0) (st.current 0)
  rw [ite_eq_left (by decide),rep.reserves,unpackLow _ h.low] at part
  rw [rep.reserves] at load
  exact Storage.join (Storage.join (Storage.join (first i e st) load) part) (respond i e _ _)

theorem readB (rep : Represents st s) (h : Bounds s) :
    Storage.Plain code i e ⟨120,[],[]⟩ st (2 + price st 0 + 17 + 14)
      (reply 152 (s (.scalar "reserveB"))) (st.touch 0) := by
  have load : Storage.Plain code i e ⟨121,[0],[]⟩ st (price st 0)
      ⟨122,[st.current 0],[]⟩ (st.touch 0) := Storage.loadStep rfl (by simp)
  have part := high i e (st.touch 0) (st.current 0)
  rw [rep.reserves,unpackHigh _ h.low] at part
  rw [rep.reserves] at load
  exact Storage.join (Storage.join (Storage.join (second i e st) load) part) (respond i e _ _)

theorem readShares (rep : Represents st s) :
    Storage.Plain code i e ⟨104,[],[]⟩ st (Query.shares.cost i st)
      (reply 152 (S s)) (st.touch 1) := by
  have load : Storage.Plain code i e ⟨106,[1],[]⟩ st (price st 1)
      ⟨107,[st.current 1],[]⟩ (st.touch 1) := Storage.loadStep rfl (by simp)
  rw [rep.issued] at load
  exact Storage.join (Storage.join (Storage.join (supply i e st) load) (issued i e _ _))
    (respond i e _ _)

theorem readUnits (rep : Represents st s) (addr : arg i 4 < 2^160) :
    Storage.Plain code i e ⟨87,[arg i 4],[]⟩ st (Query.units.cost i st)
      (reply 152 (U s (arg i 4))) (Query.units.after i st) := by
  let k := slotOf (arg i 4)
  have load : Storage.Plain code i e ⟨90,[k],[]⟩ st (price st k)
      ⟨91,[st.current k],[]⟩ (st.touch k) := Storage.loadStep rfl (by simp)
  have beginLP := lp i e st (arg i 4)
  rw [key _ addr] at beginLP
  rw [show st.current k = U s (arg i 4) from rep.units _ addr] at load
  exact Storage.join (Storage.join (Storage.join beginLP load) (lookup i e _ _)) (respond i e _ _)

theorem addressFit (ok : Decodes .balanceOf i) : arg i 4 < 2^160 := by
  have addr : arg i 4 >>> 160 = 0 := (clean_iff _ _).mp ok.2.2 rfl
  rwa [Nat.shiftRight_eq_div_pow,Nat.div_eq_zero_iff_lt (by decide)] at addr

theorem reads (rep : Represents st s) (h : Bounds s) {q : Query} (ok : Decodes q.method i) :
    Storage.Plain code i e (body i q.method) st (q.cost i st)
        (reply 152 (q.value i s)) (q.after i st) := by
  cases q with
  | a => exact readA i e rep h
  | b => exact readB i e rep h
  | shares => exact readShares i e rep
  | units => exact readUnits i e rep (addressFit _ ok)

theorem last (n : Nat) :
    step code i (reply 152 n) = .halt 0 false (write 32 n) := by
  change Action.halt (expand (write 32 n) 0 32) false (slice (write 32 n) 0 32) = _
  simp [expand,slice,List.take_of_length_le]

end View
end FormalEVM.Liquidity
