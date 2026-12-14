import FormalEVM.Market.Prices
import FormalEVM.World.Reject

namespace FormalEVM.Market.Price
open EVM DSL.Exchange Exchange.Price
set_option maxRecDepth 40000
set_option maxHeartbeats 2000000

def entry : Exact → Nat
  | .input => 1242
  | .output => 1284

def cost (e : Exact) (r : DSL.Result) :=
  fee 63 1239 e r + match r with
    | .success _ => 12
    | .failure _ => 0

def landingAt (m : Bytes) (ret : Nat) (xs : List Nat) (q : Operands) : DSL.Result → Frame
  | .failure _ => ⟨63,q.a::q.b::ret::xs,m⟩
  | .success n => ⟨ret,n::xs,m⟩

theorem checked (e : Exact) : check code (entry e) 63 1239 e = true := by
  cases e
  · exact priceInputChecked
  · exact priceOutputChecked

private theorem resume (i : Input) (m : Bytes) (n ret : Nat) (xs : List Nat)
    (room : xs.length ≤ 1017) (valid : ret ∈ jumpdests code) :
    Path code i ⟨1239,n::ret::xs,m⟩ 12 ⟨ret,n::xs,m⟩ := by
  refine Path.first (g:=1) (b:=⟨1240,n::ret::xs,m⟩) rfl (by simp; omega) ?_
  refine Path.first (g:=3) (b:=⟨1241,ret::n::xs,m⟩) rfl (by simp; omega) ?_
  refine Path.first (g:=8) (b:=⟨ret,n::xs,m⟩) ?_ (by simp; omega) (.refl _)
  have op : (code[1241]?.getD 0).toNat = 0x56 := by decide +kernel
  simp only [step,op,ite_eq_left valid]

/-- Includes the actual return jump to any valid continuation, so every
    direct or routed order can reuse the same two arithmetic paths. -/
theorem run (e : Exact) (i : Input) (m : Bytes) (x y n ret : Nat) (xs : List Nat)
    (wx : x < modulus) (wy : y < modulus) (wn : n < modulus)
    (pos : 0 < n ∨ e = .output ∧ 0 < x) (valid : ret ∈ jumpdests code)
    (room : xs.length ≤ 1017) :
    Path code i ⟨entry e,x::y::n::ret::xs,m⟩ (cost e (price e x y n))
      (landingAt m ret xs (evaluate e x y n) (price e x y n)) := by
  have h := runTail (checked e) i m (ret::xs) (by simp; omega) x y n wx wy wn pos
  cases eq : price e x y n with
  | failure _ => rw [eq] at h; exact h
  | success v =>
    rw [eq] at h
    exact h.trans (resume i m v ret xs room valid)

end FormalEVM.Market.Price
