import FormalEVM.DSL.Examples.LiquidityLP
import FormalEVM.DSL.Examples.V1Complete

namespace FormalEVM.DSL.Examples.Liquidity

open V1 (Direction pull push replies request)

def seedMethod := (Liquidity.method "seed").getD Liquidity.initializer
def provideMethod := (Liquidity.method "provide").getD Liquidity.initializer
def removeMethod := (Liquidity.method "remove").getD Liquidity.initializer
def transferMethod := (Liquidity.method "transfer").getD Liquidity.initializer

theorem seed_lookup : Liquidity.method "seed" = some seedMethod := rfl
theorem provide_lookup : Liquidity.method "provide" = some provideMethod := rfl
theorem remove_lookup : Liquidity.method "remove" = some removeMethod := rfl
theorem transfer_lookup : Liquidity.method "transfer" = some transferMethod := rfl

-- All four exchange operations are definitionally the same rules as V1.
theorem swap_lookup (d : Direction) : Liquidity.method d.swap = some d.swapMethod := by
  cases d <;> rfl

theorem buy_lookup (d : Direction) : Liquidity.method d.buy = some d.buyMethod := by
  cases d <;> rfl

private theorem pull_def (h) : TokenABI.select "transferFrom" .bool h = pull := rfl
private theorem push_def (h) : TokenABI.select "transfer" .bool h = push := rfl

variable {s : State} {lp dst m a b n : Nat} {p : Plan} {rs : List Reply} {static : Bool}

set_option maxHeartbeats 4000000
set_option maxRecDepth 8000

theorem execute_seed (user : lp < 2^160) (valid : lp ≠ 0) (other : lp ≠ 256)
    (fitsA : a < 2^256) (fitsB : b < 2^256) (ha : 0 < a) (hb : 0 < b) (vacant : S s = 0) :
    seedMethod.execute (request s lp a b) replies = some (seedPlan lp a b) := by
  unfold S at vacant
  simp [seedMethod,Contract.method,Liquidity,guardCalls,request,replies,Method.execute,
    Signature.accepts,Ty.fits,fitsA,fitsB,List.foldlM,Frame.step,Frame.apply,enabled,Expr.eval,
    ha,hb,other,valid,vacant,pull_def,Frame.interact,wireArgs,Expr.output,user,Frame.close,
    Expr.key,Change.update,Method.outputValue,underfunded,Equation.underfunded,equation,
    Update.target,seedPlan,pull]

theorem execute_transfer (user : lp < 2^160) (valid : lp ≠ 0)
    (target : dst < 2^160) (nonzero : dst ≠ 0) (other : dst ≠ 256)
    (wire : m < 2^256) (fits : m ≤ U s lp) :
    transferMethod.execute (request s lp dst m) [] = some (transferPlan lp dst m) := by
  unfold U at fits
  simp [transferMethod,Contract.method,Liquidity,guardCalls,request,Method.execute,
    Signature.accepts,Ty.fits,target,wire,List.foldlM,Frame.step,Frame.apply,enabled,Expr.eval,
    fits,other,valid,nonzero,wireArgs,Expr.output,user,Frame.close,Expr.key,Change.update,
    Method.outputValue,underfunded,Equation.underfunded,equation,Update.target,transferPlan]
  by_cases same : lp = dst <;> simp [same]
  simp [Ne.symm same]

def liquidityRequest (s : State) (lp m a b : Nat) : Context :=
  {args := [m,a,b],sender := lp,read := s}

theorem execute_provide (user : lp < 2^160) (valid : lp ≠ 0) (other : lp ≠ 256)
    (wire : m < 2^256) (wa : a < 2^256) (wb : b < 2^256)
    (active : 0 < S s) (pos : 0 < m) (cap : m ≤ 10^36 - S s)
    (ha : charge (X s) m (S s) ≤ a) (hb : charge (Y s) m (S s) ≤ b) :
    provideMethod.execute (liquidityRequest s lp m a b) replies = some (adding s lp m) := by
  have left := Nat.lt_of_le_of_lt ha wa
  have right := Nat.lt_of_le_of_lt hb wb
  have ample (z : Nat) : 1 ≤ z + S s := by omega
  have bound : S s ≤ 10^36 := by omega
  simp only [X,Y,S,charge] at left right ample active bound cap ha hb
  simp [provideMethod,Contract.method,Liquidity,guardCalls,liquidityRequest,replies,
    Method.execute,Signature.accepts,Ty.fits,wire,wa,wb,List.foldlM,Frame.step,Frame.apply,
    enabled,Expr.eval,active,Nat.ne_of_gt active,pos,cap,ha,hb,ample,bound,other,valid,pull_def,Frame.interact,
    wireArgs,Expr.output,user,left,right,Frame.close,Expr.key,Change.update,Method.outputValue,
    underfunded,Equation.underfunded,equation,Update.target,adding,providePlan,pull,charge,X,Y,S]

theorem execute_remove (h : Valid s)
    (user : lp < 2^160) (valid : lp ≠ 0) (other : lp ≠ 256)
    (wire : m < 2^256) (wa : a < 2^256) (wb : b < 2^256)
    (pos : 0 < m) (fits : m ≤ U s lp)
    (ha : a ≤ payout (X s) m (S s)) (hb : b ≤ payout (Y s) m (S s))
    (nonzero : 0 < payout (X s) m (S s) + payout (Y s) m (S s))
    (fa : payout (X s) m (S s) < 2^256) (fb : payout (Y s) m (S s) < 2^256) :
    removeMethod.execute (liquidityRequest s lp m a b) replies = some (exiting s lp m) := by
  have enough := Nat.le_trans fits (h.limit lp)
  have active := Nat.lt_of_lt_of_le pos enough
  have left := Nat.not_lt_of_ge (payout_le enough (X s))
  have right := Nat.not_lt_of_ge (payout_le enough (Y s))
  have funds := Nat.not_lt_of_ge fits
  have total := Nat.not_lt_of_ge enough
  simp only [U,X,Y,S,payout] at fits left right funds total active ha hb fa fb nonzero
  simp [removeMethod,Contract.method,Liquidity,guardCalls,liquidityRequest,replies,Method.execute,
    Signature.accepts,Ty.fits,wire,wa,wb,List.foldlM,Frame.step,Frame.apply,enabled,Expr.eval,
    Nat.ne_of_gt active,pos,ha,hb,fa,fb,fits,nonzero,other,valid,push_def,Frame.interact,wireArgs,Expr.output,
    user,left,right,funds,total,Frame.close,Expr.key,Change.update,Method.outputValue,underfunded,
    Equation.underfunded,equation,Update.target,exiting,removePlan,push,payout,X,Y,S]

end FormalEVM.DSL.Examples.Liquidity
