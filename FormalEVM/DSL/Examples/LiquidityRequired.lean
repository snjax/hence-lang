import FormalEVM.DSL.Examples.LiquidityExecution

namespace FormalEVM.DSL.Examples.Liquidity

open V1 (pull push replies)
private theorem pull_def (h) : TokenABI.select "transferFrom" .bool h = pull := rfl
private theorem push_def (h) : TokenABI.select "transfer" .bool h = push := rfl

variable {s : State} {lp dst m a b n : Nat} {p : Plan} {rs : List Reply} {static : Bool}

set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

theorem seed_required (user : lp < 2^160)
    (exec : seedMethod.execute {args := [a,b],sender := lp,read := s,static} rs = some p)
    (returned : p.result = .success n) :
    a < 2^256 ∧ b < 2^256 ∧ S s = 0 ∧ 0 < a ∧ 0 < b ∧ lp ≠ 0 ∧ lp ≠ 256 ∧
    rs = replies ∧ static = false := by
  have checks := Method.required exec returned
  simp [seedMethod,Contract.method,Liquidity,guardCalls,Required,
    Signature.accepts,Ty.fits,Expr.eval,pull_def,wireArgs,Expr.output,user,pull] at checks
  obtain ⟨⟨ha,hb⟩,empty,pa,pb,valid,other,st,_,_,_,rfl,rfl,_,_,_,rfl,rfl,_,rfl⟩ := checks
  exact ⟨ha,hb,empty,Nat.pos_of_ne_zero pa,Nat.pos_of_ne_zero pb,valid,other,rfl,st⟩

theorem transfer_required
    (exec : transferMethod.execute {args := [dst,m],sender := lp,read := s,static} rs = some p)
    (returned : p.result = .success n) :
    dst < 2^160 ∧ m < 2^256 ∧ lp ≠ 0 ∧ dst ≠ 0 ∧ dst ≠ 256 ∧ m ≤ U s lp ∧
    rs = [] ∧ static = false := by
  have checks := Method.required exec returned
  simp [transferMethod,Contract.method,Liquidity,guardCalls,Required,
    Signature.accepts,Ty.fits,Expr.eval] at checks
  obtain ⟨⟨target,wire⟩,valid,nonzero,other,fit,st,done⟩ := checks
  exact ⟨target,wire,valid,nonzero,other,fit,done,st⟩

theorem provide_required (user : lp < 2^160)
    (exec : provideMethod.execute {args := [m,a,b],sender := lp,read := s,static} rs = some p)
    (returned : p.result = .success n) :
    m < 2^256 ∧ a < 2^256 ∧ b < 2^256 ∧ 0 < S s ∧ 0 < m ∧ m ≤ 10^36 - S s ∧
    lp ≠ 0 ∧ lp ≠ 256 ∧ charge (X s) m (S s) ≤ a ∧ charge (Y s) m (S s) ≤ b ∧
    rs = replies ∧ static = false := by
  have checks := Method.required exec returned
  simp [provideMethod,Contract.method,Liquidity,guardCalls,Required,
    Signature.accepts,Ty.fits,Expr.eval,pull_def,wireArgs,Expr.output,user,pull] at checks
  obtain ⟨⟨wire,wa,wb⟩,active,pos,cap,valid,other,ha,hb,st,_,_,_,rfl,rfl,_,_,_,rfl,rfl,_,rfl⟩ := checks
  have ample (z : Nat) : 1 ≤ z + s (.scalar "shares") := by omega
  simp [active,ample] at ha hb
  split at cap
  · simp at cap
    exact ⟨wire,wa,wb,Nat.pos_of_ne_zero active,Nat.pos_of_ne_zero pos,cap,valid,other,ha,hb,rfl,st⟩
  · contradiction

theorem remove_required (h : Valid s) (user : lp < 2^160)
    (exec : removeMethod.execute {args := [m,a,b],sender := lp,read := s,static} rs = some p)
    (returned : p.result = .success n) :
    m < 2^256 ∧ a < 2^256 ∧ b < 2^256 ∧ 0 < m ∧ m ≤ U s lp ∧ lp ≠ 0 ∧ lp ≠ 256 ∧
    a ≤ payout (X s) m (S s) ∧ b ≤ payout (Y s) m (S s) ∧
    0 < payout (X s) m (S s) + payout (Y s) m (S s) ∧
    payout (X s) m (S s) < 2^256 ∧ payout (Y s) m (S s) < 2^256 ∧
    rs = replies ∧ static = false := by
  have checks := Method.required exec returned
  simp [removeMethod,Contract.method,Liquidity,guardCalls,Required,
    Signature.accepts,Ty.fits,Expr.eval,push_def,wireArgs,Expr.output,user,push] at checks
  obtain ⟨⟨wire,wa,wb⟩,pos,fit,valid,other,ha,hb,both,st,fa,_,_,rfl,rfl,fb,_,_,rfl,rfl,_,rfl⟩ := checks
  have active := Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.pos_of_ne_zero pos)
    (Nat.le_trans fit (h.limit lp)))
  unfold S at active
  simp [active] at ha hb both fa fb
  refine ⟨wire,wa,wb,Nat.pos_of_ne_zero pos,fit,valid,other,ha,hb,?_,?_,?_,rfl,st⟩
  · apply Nat.pos_of_ne_zero; simpa [payout,X,Y,S,active] using both
  · split at fa <;> first | assumption | contradiction
  · split at fb <;> first | assumption | contradiction

end FormalEVM.DSL.Examples.Liquidity
