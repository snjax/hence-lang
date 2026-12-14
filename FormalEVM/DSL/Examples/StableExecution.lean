import FormalEVM.DSL.Examples.StableShape

namespace FormalEVM.DSL.Examples.Stable
open StableMath

def request (s : State) (sender amount minimum : Nat) : Context :=
  {args := [amount,minimum],sender,read := s}

def replies : List Reply := [.returned 1,.returned 1]

def plan (p : Route) (sender amount g : Nat) : Plan :=
  let pay := payout g (unit p.output)
  let cut := admin g (unit p.output)
  {result := .success pay,
   trace := [.call p.input Terms.pull [sender,257,amount] (.certified "Token") .closed (.returned 1),
             .call p.output Terms.push [sender,pay] (.certified "Token") .closed (.returned 1),
             .log "Exchange" [sender,p.input,p.output,amount,pay,cut]],
   updates := [.credit (reserve p.input) (amount * unit p.input),
     .debit (reserve p.output) (debited g (unit p.output)),
     .credit (treasury p.output) cut]}

variable {p : Route} {s : State} {sender amount minimum d v : Nat}

theorem read_x (p : Route) (s : State) : s (.field "reserve" p.input) = p.x s := rfl
theorem read_y (p : Route) (s : State) : s (.field "reserve" p.output) = p.y s := rfl
theorem read_z (p : Route) (s : State) : s (.field "reserve" p.third) = p.z s := rfl

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 6000 in
theorem execute (q : Priced p s amount minimum d v)
    (user : sender < 2^160) (other : sender ≠ 257) :
    (Terms.method p).execute (request s sender amount minimum) replies =
      some (plan p sender amount (p.y s - v)) := by
  have minFit := Nat.lt_of_le_of_lt q.enough q.fit
  have covered := Nat.not_lt_of_ge q.covered
  have enough := q.enough
  have fit := q.fit
  have fees := q.fees
  have upper := fee_bound (p.y s - v)
  simp [debited,admin,payout,fee] at covered enough fit fees upper
  simp [Terms.method,Terms.check,Terms.guard,Terms.dx,Terms.r,Terms.w,Terms.u,
    Terms.gross,Terms.charge,Terms.cut,Terms.paid,Terms.debit,Terms.pull,Terms.push,
    request,replies,Method.execute,Signature.accepts,Ty.fits,q.wire,minFit,
    List.foldlM,Frame.step,Frame.apply,enabled,Expr.eval,Terms.eval_d,Terms.eval_v p q.hd,
    q.hd,q.hv,read_x,read_y,read_z,q.positive,q.limit,q.hx,q.hy,q.hz,q.gain,Nat.le_of_lt q.gain,
    other,upper,Nat.ne_of_gt (unit_pos p.output),enough,Frame.interact,wireArgs,Expr.output,user,
    p.wireIn,p.wireOut,fit,fees,Frame.close,Expr.key,Change.update,Method.outputValue,
    underfunded,Equation.underfunded,equation,Update.target,covered,p.separate,Ne.symm p.separate,
    plan,reserve,treasury,debited,admin,payout,fee]

end FormalEVM.DSL.Examples.Stable
