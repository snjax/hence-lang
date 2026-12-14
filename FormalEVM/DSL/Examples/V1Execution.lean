import FormalEVM.DSL.Examples.V1Math

namespace FormalEVM.DSL.Examples.V1

def Direction.inAsset : Direction → Nat
  | .aToB => 30
  | .bToA => 40

def Direction.outAsset : Direction → Nat
  | .aToB => 40
  | .bToA => 30

def Direction.swap : Direction → String
  | .aToB => "swapA"
  | .bToA => "swapB"

def Direction.buy : Direction → String
  | .aToB => "buyB"
  | .bToA => "buyA"

def pull : Signature := ⟨"transferFrom",[.address,.address,.uint],.bool,.nonpayable⟩
def push : Signature := ⟨"transfer",[.address,.uint],.bool,.nonpayable⟩

private theorem pull_def (h) : TokenABI.select "transferFrom" .bool h = pull := rfl
private theorem push_def (h) : TokenABI.select "transfer" .bool h = push := rfl

def settledPlan (d : Direction) (caller dx dy result : Nat) : Plan :=
  {result := .success result,
   trace := [.call d.inAsset pull [caller,256,dx] (.certified "Token") .closed (.returned 1),
             .call d.outAsset push [caller,dy] (.certified "Token") .closed (.returned 1),
             .log "Swap" [caller,d.inAsset,dx,dy]],
   updates := [.credit d.input dx,.debit d.output dy]}

def request (s : State) (sender amount tolerance : Nat) : Context :=
  {args := [amount,tolerance],sender,read := s}

def replies : List Reply := [.returned 1,.returned 1]

def Direction.swapMethod (d : Direction) : Method := (V1.method d.swap).getD V1.initializer
def Direction.buyMethod (d : Direction) : Method := (V1.method d.buy).getD V1.initializer

theorem Direction.swap_lookup (d : Direction) : V1.method d.swap = some d.swapMethod := by
  cases d <;> rfl
theorem Direction.buy_lookup (d : Direction) : V1.method d.buy = some d.buyMethod := by
  cases d <;> rfl

variable {s next : State} {sender dx dy minimum maximum : Nat}

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 6000 in
theorem execute_in (d : Direction)
    (user : sender < 2^160) (other : sender ≠ 256)
    (wire : dx < 2^256) (limit : minimum < 2^256) (positive : 0 < minimum)
    (hx : 0 < s d.input) (hy : 0 < s d.output)
    (fit : exactIn (s d.input) (s d.output) dx < 2^256)
    (enough : minimum ≤ exactIn (s d.input) (s d.output) dx) :
    let dy := exactIn (s d.input) (s d.output) dx
    d.swapMethod.execute (request s sender dx minimum) replies =
      some (settledPlan d sender dx dy dy) := by
  have nonzero : 1000 * s d.input ≠ 0 := by omega
  have bound := input_bound hx hy dx
  have covered := Nat.not_lt_of_ge (Nat.le_of_lt bound)
  cases d <;>
    simp [Direction.input, Direction.output, exactIn] at hx enough nonzero fit covered
  all_goals
    simp [Direction.swapMethod,Direction.swap,Contract.method,V1,guardCalls,request,replies,
      Method.execute,Signature.accepts,Ty.fits,wire,limit,List.foldlM,Frame.step,Frame.apply,
      enabled,Expr.eval,nonzero,hx,positive,enough,other,pull_def,push_def,Frame.interact,
      wireArgs,Expr.output,user,fit,Frame.close,Expr.key,Change.update,Method.outputValue,
      underfunded,Equation.underfunded,equation,Update.target,covered,settledPlan,
      Direction.inAsset,Direction.outAsset,Direction.input,Direction.output,exactIn,pull,push]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 6000 in
theorem execute_out (d : Direction)
    (user : sender < 2^160) (other : sender ≠ 256)
    (wire : dy < 2^256) (limit : maximum < 2^256) (positive : 0 < dy)
    (hx : 0 < s d.input) (hy : dy < s d.output)
    (enough : exactOut (s d.input) (s d.output) dy ≤ maximum) :
    let dx := exactOut (s d.input) (s d.output) dy
    d.buyMethod.execute (request s sender dy maximum) replies =
      some (settledPlan d sender dx dy dx) := by
  have nonzero : v1NetPermille * (s d.output - dy) ≠ 0 := by omega
  have fit := Nat.lt_of_le_of_lt enough limit
  have fits := Nat.le_of_lt hy
  have covered := Nat.not_lt_of_ge fits
  cases d <;>
    simp [Direction.input, Direction.output, exactOut] at hx hy enough nonzero fit fits covered
  all_goals
    simp [Direction.buyMethod,Direction.buy,Contract.method,V1,guardCalls,request,replies,
      Method.execute,Signature.accepts,Ty.fits,wire,limit,List.foldlM,Frame.step,Frame.apply,
      enabled,Expr.eval,nonzero,hx,hy,positive,enough,other,pull_def,push_def,Frame.interact,
      wireArgs,Expr.output,user,fit,Frame.close,Expr.key,Change.update,Method.outputValue,
      underfunded,Equation.underfunded,equation,Update.target,covered,settledPlan,
      Direction.inAsset,Direction.outAsset,Direction.input,Direction.output,exactOut,pull,push]

theorem settled_iff {d : Direction} {result : Nat} (pre : V1.invariant s)
    (fair : Fair (s d.input) (s d.output) dx dy) (fits : dy ≤ s d.output) :
    (settledPlan d sender dx dy result).realizes V1 s next ↔ next = d.update s dx dy := by
  simp only [settledPlan,Plan.realizes,d.equations_iff]
  constructor
  · exact fun h => h.1.2
  · rintro rfl
    exact ⟨⟨fits,rfl⟩,d.preserves pre fair fits⟩

theorem swap_iff (d : Direction) {out : Outcome} (pre : V1.invariant s)
    (user : sender < 2^160) (other : sender ≠ 256)
    (wire : dx < 2^256) (limit : minimum < 2^256) (positive : 0 < minimum)
    (hx : 0 < s d.input) (hy : 0 < s d.output)
    (fit : exactIn (s d.input) (s d.output) dx < 2^256)
    (enough : minimum ≤ exactIn (s d.input) (s d.output) dx) :
    let dy := exactIn (s d.input) (s d.output) dx
    V1.admits d.swap (request s sender dx minimum) replies out next ↔
    out = (settledPlan d sender dx dy dy).toOutcome ∧ next = d.update s dx dy := by
  have addr : Ty.address.fits sender = true := by simp [Ty.fits,user]
  have bound := Nat.le_of_lt (input_bound hx hy dx)
  unfold Contract.admits
  rw [d.swap_lookup]
  simp only [V1.checked,execute_in d user other wire limit positive hx hy fit enough,
    Option.some.injEq]
  simp [settled_iff pre (input_fair hx _ dx) bound,request,addr,pre]

theorem buy_iff (d : Direction) {out : Outcome} (pre : V1.invariant s)
    (user : sender < 2^160) (other : sender ≠ 256)
    (wire : dy < 2^256) (limit : maximum < 2^256) (positive : 0 < dy)
    (hx : 0 < s d.input) (hy : dy < s d.output)
    (enough : exactOut (s d.input) (s d.output) dy ≤ maximum) :
    let dx := exactOut (s d.input) (s d.output) dy
    V1.admits d.buy (request s sender dy maximum) replies out next ↔
    out = (settledPlan d sender dx dy dx).toOutcome ∧ next = d.update s dx dy := by
  have addr : Ty.address.fits sender = true := by simp [Ty.fits,user]
  unfold Contract.admits
  rw [d.buy_lookup]
  simp only [V1.checked,execute_out d user other wire limit positive hx hy enough,
    Option.some.injEq]
  simp [settled_iff pre (output_fair hy _) (Nat.le_of_lt hy),request,addr,pre]

end FormalEVM.DSL.Examples.V1
