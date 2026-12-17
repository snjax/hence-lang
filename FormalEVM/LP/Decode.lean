import FormalEVM.LP.Dispatch

namespace FormalEVM.LP
open EVM IR
open Token (Method arg)
set_option maxHeartbeats 700000
set_option maxRecDepth 12000

/-- Propose the fallthrough of the address guard. Skip PUSH data while
    finding JUMPI. The path certificate below checks both destinations. -/
private def afterGuard : Bytes → Nat → Nat → Nat
  | [], _, _ => 0
  | _::bs, pc, n+1 => afterGuard bs (pc+1) n
  | op::bs, pc, 0 =>
    if op = 0x57 then pc+1 else afterGuard bs (pc+1) (EVM.width op.toNat)

def addressResume (c : Bytes) (pc : Nat) (m : Method) :=
  if (Token.inputTypes m).contains .address then afterGuard (c.drop pc) pc 0 else pc

-- A byte resembling JUMPI inside a PUSH immediate is not an instruction.
#guard addressResume [0x61, 0x57, 0x57, 0x57] 0 .transfer == 4
#guard addressResume [0x61, 0x57, 0x57] 0 .transfer == 0

def resume (m : Method) := addressResume code (body m) m

def stack (m : Method) (i : Input) : List Nat :=
  match m with
  | .balanceOf | .allowance | .approve => [arg i 4]
  | .transfer => [arg i 4,0]
  | .transferFrom => [arg i 4,arg i 36,1]
  | _ => []

def addressCost : Method → Nat
  | .balanceOf | .approve => 28
  | .allowance => 37
  | .transfer => 30
  | .transferFrom => 43
  | _ => 0

def fee (m : Method) := price m + addressCost m

variable {m : Method} {i : Input} {s : Storage.State} {e : Storage.Env}

theorem addressPath (ok : Token.Accepts m i) (e : Storage.Env) (s : Storage.State) :
    Storage.Plain code i e {} s (fee m)
      ⟨if Token.dirty m i = 0 then resume m else reject,stack m i,[]⟩ s := by
  refine Storage.join (enter ok e s) ?_
  cases m with
  | balanceOf => exact Paths.checkBalance i e s
  | approve => exact Paths.checkSpender i e s
  | transfer => exact Paths.checkReceiver i e s
  | transferFrom => exact Paths.checkFrom i e s
  | allowance =>
    simp only [Token.dirty,Nat.or_comm (arg i 36)]
    exact Paths.checkPair i e s
  | _ => exact .refl _ _

theorem decode (ok : Decodes m i) (e : Storage.Env) (s : Storage.State) :
    Storage.Plain code i e {} s (fee m) ⟨resume m,stack m i,[]⟩ s := by
  obtain ⟨a,b⟩ := (decoded_iff _ _).mp ok
  have p := addressPath a e s
  rwa [ite_eq_left b] at p

/-- Unassigned buckets, signature mismatches, truncated calldata, value and
    dirty high bits all reach the same empty REVERT, or run out of gas. -/
theorem malformed (i : Input) (bad : ∀ m, ¬ Decodes m i) (e : Storage.Env) (s : Storage.State) :
    ∃ cost, cost ≤ 124 ∧ ∀ gas, Storage.run code i e gas s = Region.denied s cost gas := by
  by_cases seen : ∃ m, Token.Accepts m i
  · obtain ⟨m,ok⟩ := seen
    have dirty : Token.dirty m i ≠ 0 := fun h => bad m ((decoded_iff _ _).mpr ⟨ok,h⟩)
    have p := addressPath ok e s
    rw [ite_eq_right dirty] at p
    exact ⟨fee m+5,by cases m <;> decide,Region.abort rejectValid (by cases m <;> simp [stack]) p⟩
  · have miss : ∀ m, ¬ Token.Accepts m i := fun m h => seen ⟨m,h⟩
    refine ⟨_,?_,unknown i miss e s⟩
    cases dispatch i with
    | none => decide
    | some m => cases m <;> decide

theorem Decodes.first (ok : Decodes m i)
    (addr : m = .transfer ∨ m = .approve ∨ m = .balanceOf ∨ m = .allowance ∨ m = .transferFrom) :
    arg i 4 < 2^160 := by
  have h := ((decoded_iff _ _).mp ok).2
  rcases addr with rfl|rfl|rfl|rfl|rfl <;>
    simp only [Token.dirty,Nat.shiftRight_or_distrib,Nat.or_eq_zero_iff] at h <;>
    simp only [Nat.shiftRight_eq_div_pow,
      Nat.div_eq_zero_iff_lt (show 0 < 2^160 by decide)] at h <;> grind

theorem Decodes.second (ok : Decodes m i) (addr : m = .allowance ∨ m = .transferFrom) :
    arg i 36 < 2^160 := by
  have h := ((decoded_iff _ _).mp ok).2
  rcases addr with rfl|rfl <;>
    simp only [Token.dirty,Nat.shiftRight_or_distrib,Nat.or_eq_zero_iff] at h <;>
    simp only [Nat.shiftRight_eq_div_pow,
      Nat.div_eq_zero_iff_lt (show 0 < 2^160 by decide)] at h <;> grind

end FormalEVM.LP
