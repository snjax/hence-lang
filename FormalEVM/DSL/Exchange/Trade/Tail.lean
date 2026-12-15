import FormalEVM.DSL.Exchange.Trade.Settle

namespace FormalEVM.DSL.Exchange.Full.Trade
open Liquidity
open Service (Answer)

variable {a : Ambient} {s : State} {rs : List Answer} {tr : Trace}
    {caller : Nat} {args : List Nat} {static silent : Bool}
    {qty bound px target : Expr} {n m p to reserve : Nat}

theorem slippage {c : Context} {vs : List Nat} {xs : List Service.Action} {ts : List Ty}
    {ys : List Expr} {yes : Verdict}
    (strict : Bool) (pre : Ambient.Clean s) (hn : Eval c vs qty n) (hm : Eval c vs bound m)
    (next : n ≤ m → Matches a s (run c (live rs tr vs) xs ts ys) yes) :
    Matches a s (run c (live rs tr vs) (Term.demand (if strict then qty.lt bound else qty.le bound) :: xs) ts ys)
      (if strict && n == m then stop s rs tr else if n ≤ m then yes else stop s rs tr) := by
  rw [run_demand]
  rcases Nat.lt_trichotomy n m with lt|eq|gt
  · cases strict <;> simp [Expr.eval,hn.now,hm.now,lt,Nat.le_of_lt lt,Nat.ne_of_lt lt] <;> exact next (Nat.le_of_lt lt)
  · subst m
    cases strict <;> simp [Expr.eval,hn.now,hm.now]
    · exact next (Nat.le_refl n)
    · exact Matches.done pre _ _ _ _
  · cases strict <;> simp [Expr.eval,hn.now,hm.now,Nat.not_le_of_lt gt,Nat.not_lt_of_ge (Nat.le_of_lt gt),Nat.ne_of_gt gt] <;>
      exact Matches.done pre _ _ _ _

theorem refundETH (ok : a.Valid) (pre : Ambient.Clean s) (h : Valid s)
    (sender : caller < 2^160) (nf : n < 2^256) (mf : m < 2^256) (pf : p < 2^256)
    (dest : to < 2^160)
    (ht : Eval (frame a s caller args static) [reserve] target to)
    (hn : Eval (frame a s caller args static) [reserve] qty n)
    (hm : Eval (frame a s caller args static) [reserve] bound m)
    (hp : Eval (frame a s caller args static) [reserve] px p) :
    Matches a s (run (frame a s caller args static) (live rs tr [reserve])
      (Build.tail .ethToToken .output target qty bound px false) [.uint] [px])
      (settle a s caller ⟨.ethToToken,.output,n,m,to,false⟩ static rs tr p) := by
  simp only [Build.tail,Bool.false_eq_true,↓reduceIte,settle,run_check]
  by_cases valid : p ≤ m
  · have amount : Eval (frame a s caller args static) [reserve] (bound.sub px) (m-p) := by
      intro tail
      simp only [Expr.eval,hm tail,hp tail]
      simp [valid]
    simp only [valid,amount.now,Option.isSome_some,ite_true,conditionalSend amount.now]
    split
    · refine payThen pre ?_ (amount.output (decide_eq_true
        (Nat.lt_of_le_of_lt (Nat.sub_le ..) mf)) (by decide)) ?_
      · simp [Expr.output,Expr.eval,frame,Ty.fits,sender]
      intro data rest
      exact buyTokens false ok pre h sender pf nf pf dest ht hp hn hp
    · exact buyTokens false ok pre h sender pf nf pf dest ht hp hn hp
  · simp [Expr.eval,hm.now,hp.now,valid]
    exact Matches.done pre _ _ _ _

theorem settleBlock (d : Direction) (e : Exact) (ok : a.Valid) (pre : Ambient.Clean s)
    (h : Valid s) (sender : caller < 2^160) (nf : n < 2^256) (mf : m < 2^256)
    (pf : p < 2^256) (dest : to < 2^160)
    (quiet : silent = true → d = .ethToToken ∧ e = .input)
    (ht : Eval (frame a s caller args static) [reserve] target to)
    (hn : Eval (frame a s caller args static) [reserve] qty n)
    (hm : Eval (frame a s caller args static) [reserve] bound m)
    (hp : Eval (frame a s caller args static) [reserve] px p) (strict : Bool := false) :
    Matches a s (run (frame a s caller args static) (live rs tr [reserve])
      (Build.tail d e target qty bound px silent strict)
      (if silent then [] else [.uint]) (if silent then [] else [px]))
      (settleAt a s caller ⟨d,e,n,m,to,silent⟩ static rs tr strict p) := by
  cases d <;> cases e
  · simp only [settleAt,show (p == m) = (m == p) from Bool.eq_iff_iff.mpr (by rw [beq_iff_eq,beq_iff_eq]; exact eq_comm)]
    exact slippage strict pre hm hp (fun _ => buyTokens silent ok pre h sender nf pf pf dest ht hn hp hp)
  · have z : silent = false := Bool.eq_false_iff.mpr (fun x => by have := (quiet x).2; contradiction)
    subst silent
    have base := refundETH (rs := rs) (tr := tr) ok pre h sender nf mf pf dest ht hn hm hp
    cases strict
    · exact base
    · have extra := slippage (yes := settle a s caller ⟨.ethToToken,.output,n,m,to,false⟩
        static rs tr p) true pre hp hm (fun _ => base)
      by_cases le : p ≤ m <;> simpa only [settleAt,settle,Build.tail,Bool.false_eq_true,le,↓reduceIte] using extra
  · have z : silent = false := Bool.eq_false_iff.mpr (fun x => by have := (quiet x).1; contradiction)
    subst silent
    simp only [settleAt,show (p == m) = (m == p) from Bool.eq_iff_iff.mpr (by rw [beq_iff_eq,beq_iff_eq]; exact eq_comm)]
    exact slippage strict pre hm hp (fun _ => buyEther ok pre h sender nf pf pf dest ht hn hp hp)
  · have z : silent = false := Bool.eq_false_iff.mpr (fun x => by have := (quiet x).1; contradiction)
    subst silent
    exact slippage strict pre hp hm (fun _ => buyEther ok pre h sender pf nf pf dest ht hp hn hp)

end FormalEVM.DSL.Exchange.Full.Trade
