import FormalEVM.Proof.Cell.Deferred.Code
import FormalEVM.Proof.Cell.Run

namespace FormalEVM.Proof.Cell.Deferred
open EVM
set_option maxRecDepth 6000
set_option maxHeartbeats 600000

def Reject (rt : Bytes) (i : Input) (dest : UInt8) :=
  ∀ stack : List Nat, stack.length ≤ 3 →
    Path rt i ⟨dest.toNat,stack,[]⟩ 5 ⟨dest.toNat+3,0::0::stack,[]⟩ ∧
    step rt i ⟨dest.toNat+3,0::0::stack,[]⟩ = .halt 0 true []

variable (pre : Bytes) (dest : UInt8) (i : Input) (stk : List Nat)

theorem jump (tail : Bytes) (bad : Nat) (small : stk.length ≤ 3)
    (ok : dest.toNat ∈ jumpdests (pre ++ (gate dest ++ tail))) :
    Path (pre ++ (gate dest ++ tail)) i ⟨pre.length,bad::stk,[]⟩ 13
      ⟨if bad = 0 then pre.length+3 else dest.toNat,stk,[]⟩ := by
  refine Path.first (g := 3) (b := ⟨pre.length+2,dest.toNat::bad::stk,[]⟩) ?_ (by simp; omega) ?_
  · rw [step]; dsimp only; rw [Inline.start,List.drop_length_add_append]
    change Action.next 3 ⟨_,read 1 (dest::0x57::tail)::_,_⟩ = _
    rw [show read 1 (dest::0x57::tail) = dest.toNat from by change dest.toNat * 1 + 0 = dest.toNat; omega]; rfl
  refine Path.first (g := 10) (b := ⟨if bad = 0 then pre.length+3 else dest.toNat,stk,[]⟩)
    ?_ (by simp; omega) (.refl _)
  rw [step]; dsimp only; rw [Inline.fetch]
  change (if bad = 0 then Action.next 10 ⟨pre.length+3,stk,[]⟩ else
    if dest.toNat ∈ jumpdests (pre ++ (gate dest ++ tail)) then .next 10 ⟨dest.toNat,stk,[]⟩
    else .exception) = _
  rw [ite_eq_left ok]
  split <;> rfl

theorem prepare (bad n : Nat) (small : stk.length ≤ 1) :
    Path (pre ++ save dest) i ⟨pre.length,bad::n::stk,[]⟩ 5
      ⟨pre.length+2,0::n::bad::n::stk,[]⟩ := by
  refine Path.first (g := 3) (b := ⟨pre.length+1,n::bad::n::stk,[]⟩) ?_ (by simp; omega) ?_
  · rw [step]; dsimp only; rw [Inline.start]; rfl
  refine Path.first (g := 2) (b := ⟨pre.length+2,0::n::bad::n::stk,[]⟩)
    ?_ (by simp; omega) (.refl _)
  rw [step]; dsimp only; rw [Inline.fetch]; rfl

theorem writeStep (e : Storage.Env) (s : Storage.State) (bad n : Nat) :
    Storage.step (pre ++ save dest) i e ⟨pre.length+2,0::n::bad::n::stk,[]⟩ s =
      if e.static then .exception else
        .next (Storage.sstoreCost (s.warm 0) (e.original 0) (s.current 0) n) 2301
          ⟨pre.length+3,bad::n::stk,[]⟩ (s.store e 0 n) := by
  rw [Storage.step,step]; dsimp only; rw [Inline.fetch]; rfl

theorem returned (n : Nat) (small : stk.length ≤ 1) :
    Path (pre ++ send) i ⟨pre.length,n::stk,[]⟩ 13
      ⟨pre.length+5,0::32::stk,write 32 n⟩ ∧
    step (pre ++ send) i ⟨pre.length+5,0::32::stk,write 32 n⟩ =
      .halt 0 false (write 32 n) := by
  constructor
  · refine Path.first (g := 2) (b := ⟨pre.length+1,0::n::stk,[]⟩) ?_ (by simp; omega) ?_
    · rw [step]; dsimp only; rw [Inline.start]; rfl
    refine Path.first (g := 6) (b := ⟨pre.length+2,stk,write 32 n⟩) ?_ (by simp; omega) ?_
    · rw [step]; dsimp only; rw [Inline.fetch]
      change Action.next 6 ⟨_,_,put [] 0 (write 32 n)⟩ = _
      have nonempty : write 32 n ≠ [] := by intro h; have len := congrArg List.length h; simp at len
      simp [put,slice,nonempty]
    refine Path.first (g := 3) (b := ⟨pre.length+4,32::stk,write 32 n⟩) ?_ (by simp; omega) ?_
    · rw [step]; dsimp only; rw [Inline.fetch,Inline.shift]; rfl
    refine Path.first (g := 2) (b := ⟨pre.length+5,0::32::stk,write 32 n⟩)
      ?_ (by simp; omega) (.refl _)
    rw [step]; dsimp only; rw [Inline.fetch]; rfl
  · rw [step]; dsimp only; rw [Inline.fetch]
    change Action.halt (expand (write 32 n) 0 32) false (slice (write 32 n) 0 32) = _
    simp [expand,slice,List.take_of_length_le]

end FormalEVM.Proof.Cell.Deferred
