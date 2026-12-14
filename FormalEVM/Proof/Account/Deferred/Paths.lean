import FormalEVM.Proof.Cell.Deferred.Paths
import FormalEVM.Proof.Account.Suffix

namespace FormalEVM.Proof.Account.Deferred
set_option maxRecDepth 6000
open EVM

def saveOp : Bytes := [0x81,0x33,0x55]
def save (dest : UInt8) := saveOp ++ (Cell.Deferred.gate dest ++ Cell.Deferred.send)
def suffix (mixed : Bool) (dest : UInt8) :=
  if mixed then Cell.Deferred.gate dest ++ save dest else save dest

def runtime (mixed : Bool) (r w : Nat) (fragment : Bytes) : Bytes :=
  front r w ++ (fragment ++ suffix mixed 49)

variable (pre : Bytes) (dest : UInt8) (i : Input) (stk : List Nat)

theorem prepare (e : Storage.Env) (s : Storage.State) (bad n : Nat) (small : stk.length ≤ 1) :
    Storage.Plain (pre ++ save dest) i e ⟨pre.length,bad::n::stk,[]⟩ s 5
      ⟨pre.length+2,e.caller::n::bad::n::stk,[]⟩ s := by
  refine Storage.first (g := 3) (b := ⟨pre.length+1,n::bad::n::stk,[]⟩)
    (t := s) ?_ (by simp; omega) ?_
  · rw [Storage.step,step]; dsimp only; rw [Inline.start]; rfl
  refine Storage.first (g := 2) (b := ⟨pre.length+2,e.caller::n::bad::n::stk,[]⟩)
    (t := s) ?_ (by simp; omega) (.refl _ _)
  rw [Storage.step,step]; dsimp only; rw [Inline.fetch]; rfl

theorem writeStep (e : Storage.Env) (s : Storage.State) (bad n : Nat) :
    Storage.step (pre ++ save dest) i e ⟨pre.length+2,e.caller::n::bad::n::stk,[]⟩ s =
      if e.static then .exception else
        .next (Storage.sstoreCost (s.warm e.caller) (e.original e.caller) (s.current e.caller) n) 2301
          ⟨pre.length+3,bad::n::stk,[]⟩ (s.store e e.caller n) := by
  rw [Storage.step,step]; dsimp only; rw [Inline.fetch]; rfl

end FormalEVM.Proof.Account.Deferred
