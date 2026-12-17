import FormalEVM.DSL.Exchange.Trade.Terms
import FormalEVM.DSL.Exchange.Liquidity.Branch

namespace FormalEVM.DSL.Exchange.Full.Trade
open Liquidity
open Service (Answer Action)

/-- Values already bound by the service program do not change when
    additional replies arrive from the token or a peer exchange. -/
def Eval (c : Context) (vs : List Nat) (e : Expr) (n : Nat) : Prop :=
  ∀ tail, e.eval {c with responses := vs ++ tail} = some n

variable {c : Context} {vs : List Nat} {v : Expr} {q : Nat}

theorem Eval.now (h : Eval c vs v q) : v.eval {c with responses := vs} = some q := by
  simpa using h []

theorem Eval.append (h : Eval c vs v q) (tail : List Nat) : Eval c (vs ++ tail) v q := by
  intro more
  simpa using h (tail ++ more)

theorem Eval.output {t : Ty} (h : Eval c vs v q) (fit : t.fits q = true) (scalar : t ≠ .string) :
    v.output t {c with responses := vs} = some q := by
  simp [Expr.output, h.now,fit,scalar]

variable {a : Ambient} {s : State} {rs : List Answer} {tr : Trace}
    {xs : List Action} {ts : List Ty} {ys : List Expr}

set_option maxHeartbeats 2000000 in
/-- Split the whole checked arithmetic block once. The caller selects its
    postcondition, including an exact plan equality or an admission relation.
    The failure branch works with any remaining action sequence. -/
theorem priceCases (e : Exact) {x y n : Expr} {u w amount : Nat}
    (hx : Eval c vs x u) (hy : Eval c vs y w) (hn : Eval c vs n amount)
    (P : Option Service.Plan → Result → Prop)
    (stopped : P (done rs tr []) (.failure .empty))
    (next : ∀ p, p < 2^256 → Eval c vs (Build.result e x y n) p →
      P (run c (live rs tr vs) xs ts ys) (.success p)) :
    P (run c (live rs tr vs) (Build.arithmetic e x y n xs) ts ys) (price e u w amount) := by
  cases e with
  | input =>
    simp [Build.arithmetic,Term.fits,run_check,run_demand,Build.result,Build.top,Build.bottom,
      Expr.eval,hx.now,hy.now,hn.now,price]
    by_cases H : 0 < u ∧ 0 < w ∧ amount * swapNet * w < 2^256 ∧ u * swapScale + amount * swapNet < 2^256
    · obtain ⟨hu,hw,top,bottom⟩ := H
      have nz : u * swapScale ≠ 0 := by omega
      simp [hu,hw,Nat.ne_of_gt hu,Nat.ne_of_gt hw,top,bottom,nz]
      apply next _ (Nat.lt_of_le_of_lt (Nat.div_le_self ..) top)
      intro tail
      simp [Build.result,Build.top,Build.bottom,Expr.eval,hx tail,hy tail,hn tail,nz]
    · rw [ite_eq_right H]
      repeat' first | exact stopped | omega | split
  | output =>
    simp [Build.arithmetic,Term.fits,run_check,run_demand,Build.result,Build.top,Build.bottom,
      Expr.eval,hx.now,hy.now,hn.now,price]
    by_cases H : 0 < u ∧ amount < w ∧ u * amount * swapScale < 2^256 ∧ (w - amount) * swapNet < 2^256
    · obtain ⟨hu,hw,top,bottom⟩ := H
      have gt : 1 < (w - amount) * swapNet := by omega
      have nz := Nat.ne_of_gt (Nat.zero_lt_of_lt gt)
      have fit : u * amount * swapScale / ((w - amount)*swapNet) + 1 < 2^256 := by
        by_cases z : u * amount * swapScale = 0
        · simp [z]
        have := Nat.div_lt_self (Nat.pos_of_ne_zero z) gt
        omega
      simp [hu,hw,Nat.ne_of_gt hu,Nat.ne_of_gt (Nat.zero_lt_of_lt hw),Nat.le_of_lt hw,top,bottom,nz]
      apply next _ fit
      intro tail
      simp [Build.result,Build.top,Build.bottom,Expr.eval,hx tail,hy tail,hn tail,Nat.le_of_lt hw,nz]
    · rw [ite_eq_right H]
      by_cases lt : amount < w
      · simp [lt,Nat.le_of_lt lt]
        repeat' first | exact stopped | omega | split
      · simp [lt]
        exact stopped

theorem priceBlock (e : Exact) {x y n : Expr} {u w amount : Nat}
    (pre : Ambient.Clean s)
    (hx : Eval c vs x u) (hy : Eval c vs y w) (hn : Eval c vs n amount)
    (k : Nat → Verdict)
    (next : ∀ p, p < 2^256 → Eval c vs (Build.result e x y n) p →
      Matches a s (run c (live rs tr vs) xs ts ys) (k p)) :
    Matches a s (run c (live rs tr vs) (Build.arithmetic e x y n xs) ts ys)
      (priceThen s rs tr k (price e u w amount)) := by
  exact priceCases e hx hy hn (fun plan r => Matches a s plan (priceThen s rs tr k r))
    (Matches.done pre _ _ _ _) next

theorem priceDenied (e : Exact) {x y n : Expr} {u w amount : Nat} {why : Failure}
    (hx : Eval c vs x u) (hy : Eval c vs y w) (hn : Eval c vs n amount)
    (failed : price e u w amount = .failure why) :
    run c (live rs tr vs) (Build.arithmetic e x y n xs) ts ys = done rs tr [] :=
  priceCases e hx hy hn (fun plan r => r = .failure why → plan = done rs tr [])
    (fun _ => rfl) (fun _ _ _ h => by contradiction) failed

end FormalEVM.DSL.Exchange.Full.Trade
