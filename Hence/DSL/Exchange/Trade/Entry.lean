import Hence.DSL.Exchange.Trade.Reserve

namespace Hence.DSL.Exchange.Full.Trade.Build
open Liquidity
open Service (Answer)
open Expr

def quantity : Order → Expr
  | .ether .input .. | .receive => Term.value
  | _ => arg 0

def bound : Order → Expr
  | .ether .input .. => arg 0
  | .ether .output .. => Term.value
  | .token .. => arg 1
  | .receive => lit 1

def destination : Order → Expr
  | .ether _ _ _ to => buyer to 2
  | .token _ _ _ _ to => buyer to 3
  | .receive => sender

def start (order : Order) (a : Ambient) (s : State) (caller : Nat) (static : Bool)
    (rs : List Answer) (strict : Bool := false) :=
  let t := order.trade a caller
  run (frame a s caller order.args static) (live rs)
    (Term.readReserve :: execution t.direction t.exact (quantity order)
      (bound order) (destination order) t.silent strict)
    (if t.silent then [] else [.uint])
    (if t.silent then [] else [result t.exact (x t.direction) (y t.direction) (quantity order)])

theorem reject (rs : List Answer) : Service.reject rs = done rs [] [] := rfl

theorem skipTest {rs : List Answer} {p : Prop} [Decidable p] {next : Option Service.Plan} :
    (if p then done rs [] [] else next) = if ¬p then next else done rs [] [] := by
  by_cases h : p <;> simp [h]

set_option maxHeartbeats 2000000 in
theorem gate (order : Order) (a : Ambient) (s : State) (caller : Nat) (static : Bool)
    (rs : List Answer) (valid : order.Valid) :
    program.execute order.target a {sender := caller,args := order.args,read := s,static} rs =
      if order.active a then start order a s caller static rs order.strict else done rs [] [] := by
  rw [mapped]
  cases order <;> (try (rename_i to; cases to)) <;> (try cases ‹Exact›)
  all_goals
    simp [Order.Valid] at valid
    try have f := valid.1
    try have g := valid.2
    try have i := valid.2.1
    try have j := valid.2.2
    try have k := valid.2.2.1
    try have l := valid.2.2.2
    simp [Service.Entry.execute,entry,types,outputs,actions,values,allowed,ether,token,buyer,
      Order.args,Order.payable,Order.active,recipient,Order.trade,start,quantity,destination,bound,
      run_start,run_check,run_demand,Expr.eval,timestamp,Term.value,Term.who,Ambient.inject,
      frame,Ty.fits,reject, *]
    simp only [skipTest,← ite_and,Nat.pos_iff_ne_zero,ne_eq,and_assoc,and_left_comm,and_comm]

end Hence.DSL.Exchange.Full.Trade.Build
