import FormalEVM.Flash.Hook
import FormalEVM.DSL.Pure

namespace FormalEVM.Flash.Loan
open DSL DSL.Examples
set_option maxRecDepth 12000
set_option maxHeartbeats 1000000

def request (z : State) (caller a n : Nat) : Context :=
  {read := z,sender := caller,args := [a,n]}

def replies (b v : Nat) : List Reply := [.returned b,.returned 1,.returned 1,.returned v]

def calls (a n b v : Nat) : List Effect :=
  let query := Signature.mk "balanceOf" [.address] .uint .view
  [.call 30 query [256] (.certified "Token") .closed (.returned b),
   .call 30 ⟨"transfer",[.address,.uint],.bool,.nonpayable⟩ [a,n] (.certified "Token") .closed
     (.returned 1),
   .call a ⟨"onFlash",[.uint,.uint],.bool,.nonpayable⟩ [n,fee n] .abi
     (.callback ["repay"] "flash") (.returned 1),
   .call 30 query [256] (.certified "Token") .closed (.returned v)]

def plan (a n b v : Nat) : Plan :=
  if b + fee n ≤ v then
    {result := .success (fee n),trace := calls a n b v ++ [.log "Settled" [a,n,fee n]],
     updates := [.credit (.scalar "fees") (fee n)]}
  else
    {result := .failure (.typed "Underpaid" [v,b+fee n]),trace := calls a n b v}

def accrue (z : State) (n : Nat) : State := fun key =>
  if Key.scalar "fees" = key then z key + fee n else z key

def settled (z : State) (n b v : Nat) : State :=
  if b+fee n ≤ v then accrue z n else z

private def method := (DSL.Examples.Flash.method "loan").getD DSL.Examples.Flash.initializer

private theorem bal_def (h) : TokenABI.select "balanceOf" .uint h =
    ⟨"balanceOf",[.address],.uint,.view⟩ := rfl

private theorem send_def (h) : TokenABI.select "transfer" .bool h =
    ⟨"transfer",[.address,.uint],.bool,.nonpayable⟩ := rfl

private theorem callback_def (h) : BorrowerABI.select "onFlash" .bool h =
    ⟨"onFlash",[.uint,.uint],.bool,.nonpayable⟩ := rfl

variable {caller a n b v : Nat}

theorem executePlan (z : State) (caller : Nat) (addr : a < 2^160)
    (nz : n ≠ 0) (funds : n ≤ b) (fits : b + fee n < 2^256) (word : v < 2^256) :
    method.execute (request z caller a n) (replies b v) = some (plan a n b v) := by
  have balance : b < 2^256 := by omega
  have principal : n < 2^256 := by omega
  have charging : fee n < 2^256 := by omega
  have positive : 0 < n := Nat.pos_of_ne_zero nz
  simp only [fee,Nat.reducePow] at addr fits word balance principal charging
  by_cases ok : b+fee n ≤ v <;> unfold fee at ok <;>
    simp [method,Contract.method,DSL.Examples.Flash,request,replies,Method.execute,Signature.accepts,
      Ty.fits,addr,funds,fits,word,balance,principal,charging,positive,ok,
      List.foldlM,Frame.step,Frame.apply,enabled,Expr.eval,Frame.interact,wireArgs,Expr.output,
      Frame.close,Expr.key,Change.update,Method.outputValue,underfunded,Equation.underfunded,
      equation,Update.target,plan,fee,calls,bal_def,send_def,callback_def,Frame.fail,
      Failure.fromNotice]

theorem equations (z : State) (n : Nat) :
    Equations [.credit (.scalar "fees") (fee n)] z (accrue z n) := by
  intro key
  by_cases eq : Key.scalar "fees" = key
  · subst key
    simp [equation,Update.target,Equation.holds,accrue]
  · rw [equation_untouched (by simp [Update.target,eq])]
    simp [Equation.holds,accrue,eq]

theorem realizes (z t : State) :
    (plan a n b v).realizes DSL.Examples.Flash z t ↔ t = settled z n b v := by
  unfold settled plan
  have inv := Contract.stateless_invariant (contract := DSL.Examples.Flash) rfl rfl
  split
  · constructor
    · intro h
      change Equations _ _ _ ∧ _ at h
      exact funext fun key => h.1.agree (equations z n) (by simp)
    · rintro rfl
      exact ⟨equations z n,inv _⟩
  · exact eq_comm

theorem specification (sender : caller < 2^160) (addr : a < 2^160)
    (nz : n ≠ 0) (funds : n ≤ b) (fits : b + fee n < 2^256) (word : v < 2^256)
    (z : State) (o : Outcome) (t : State) :
    DSL.Examples.Flash.admits "loan" (request z caller a n) (replies b v) o t ↔
      o = (plan a n b v).toOutcome ∧ t = settled z n b v := by
  have ok : Ty.address.fits (request z caller a n).sender = true := by simp [Ty.fits,request,sender]
  have inv := Contract.stateless_invariant (contract := DSL.Examples.Flash) rfl rfl
  have checked : DSL.Examples.Flash.valid = true := by decide +kernel
  unfold Contract.admits
  rw [show DSL.Examples.Flash.method "loan" = some method from rfl]
  simp [executePlan z caller addr nz funds fits word,ok,checked,inv]
  exact fun _ => realizes z t

end FormalEVM.Flash.Loan
