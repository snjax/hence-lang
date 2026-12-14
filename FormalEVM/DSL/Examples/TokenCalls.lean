import FormalEVM.DSL.Examples.TransferFrom

namespace FormalEVM.DSL.Examples.Token

abbrev Address := Fin (2^160)
abbrev Amount := Fin (2^256)

inductive Query where
  | name
  | symbol
  | decimals
  | totalSupply
  | balanceOf (owner : Address)
  | allowance (owner spender : Address)

def Query.methodName : Query → String
  | .name => "name"
  | .symbol => "symbol"
  | .decimals => "decimals"
  | .totalSupply => "totalSupply"
  | .balanceOf _ => "balanceOf"
  | .allowance .. => "allowance"

def Query.args : Query → List Nat
  | .balanceOf a => [a.val]
  | .allowance a b => [a.val,b.val]
  | _ => []

def Query.value (s : State) : Query → Nat
  | .name => packUTF8 "Formal Token"
  | .symbol => packUTF8 "FMT"
  | .decimals => 18
  | .totalSupply => supply
  | .balanceOf a => s (bal a.val)
  | .allowance a b => s (limit a.val b.val)

def Query.method (q : Query) := (Token.method q.methodName).getD Token.initializer

theorem Query.lookup (q : Query) : Token.method q.methodName = some q.method := by
  cases q <;> rfl

theorem Query.accepts (q : Query) : q.method.toSignature.accepts q.args = true := by
  have inputs : q.method.inputs = q.args.map (fun _ => Ty.address) := by cases q <;> rfl
  unfold Signature.accepts
  rw [inputs]
  cases q <;> simp [args,Ty.fits]

variable {s next : State} {sender : Nat} {isStatic : Bool} {out : Outcome}

theorem Query.returns (q : Query) (pre : Token.invariant s) (bounds : Limits s)
    (sender : Nat) (isStatic : Bool) :
    q.method.outputValue {args := q.args, sender, read := s, static := isStatic} =
      some (q.value s) := by
  cases q with
  | name | symbol | decimals | totalSupply => rfl
  | balanceOf a =>
    have h : s (bal a.val) < 2^256 :=
      Nat.lt_of_le_of_lt ((invariant_iff.mp pre).bound a.val) (by decide)
    change (if Ty.uint.fits (s (bal a.val)) then some _ else none) = _
    simp [Ty.fits,h,value]; rfl
  | allowance a b =>
    change (if Ty.uint.fits (s (limit a.val b.val)) then some _ else none) = _
    simp [Ty.fits,(bounds a.val b.val).1,value]; rfl

theorem query_iff (q : Query) (pre : Token.invariant s) (bounds : Limits s)
    (caller : sender < 2^160) :
    Token.admits q.methodName {args := q.args,sender,read := s,static := isStatic} [] out next ↔
      out = {result := .success (q.value s)} ∧ next = s := by
  have body : q.method.body = [] := by cases q <;> rfl
  have wire : Ty.address.fits sender = true := by simp [Ty.fits,caller]
  rw [Contract.admits_pure_iff valid q.lookup body q.accepts wire pre]
  rw [q.returns pre bounds]
  rfl

inductive Request where
  | query (view : Query)
  | transfer (dst : Address) (amount : Amount)
  | approve (spender : Address) (amount : Amount)
  | transferFrom (owner dst : Address) (amount : Amount)

def Request.name : Request → String
  | .query q => q.methodName
  | .transfer .. => "transfer"
  | .approve .. => "approve"
  | .transferFrom .. => "transferFrom"

def Request.args : Request → List Nat
  | .query q => q.args
  | .transfer dst n | .approve dst n => [dst.val,n.val]
  | .transferFrom owner dst n => [owner.val,dst.val,n.val]

def Request.output (s : State) (sender : Nat) (isStatic : Bool) : Request → Outcome
  | .query q => {result := .success (q.value s)}
  | .transfer dst n => (sendPlan s sender dst.val n.val isStatic).toOutcome
  | .approve spender n => (approvePlan sender spender.val n.val isStatic).toOutcome
  | .transferFrom owner dst n => (fromPlan s owner.val dst.val sender n.val isStatic).toOutcome

def Request.after (s : State) (sender : Nat) (isStatic : Bool) : Request → State
  | .query _ => s
  | .transfer dst n => sendNext s sender dst.val n.val isStatic
  | .approve spender n => approveNext s sender spender.val n.val isStatic
  | .transferFrom owner dst n => fromNext s owner.val dst.val sender n.val isStatic

theorem Request.exact_iff (r : Request) (pre : Token.invariant s) (bounds : Limits s)
    (caller : sender < 2^160) :
    Token.admits r.name {args := r.args,sender,read := s,static := isStatic} [] out next ↔
    out = r.output s sender isStatic ∧ next = r.after s sender isStatic := by
  cases r with
  | query q => exact query_iff q pre bounds caller
  | transfer d n => exact transfer_iff pre caller d.isLt n.isLt
  | approve p n => exact approve_iff pre caller p.isLt n.isLt
  | transferFrom owner d n => exact transferFrom_iff pre caller owner.isLt d.isLt n.isLt

theorem Request.limits (r : Request) (pre : Limits s) (sender : Nat) (isStatic : Bool) :
    Limits (r.after s sender isStatic) := by
  cases r with
  | query _ => exact pre
  | transfer d n =>
    simp only [after,sendNext]
    split
    · exact pre.move _ _ _
    · exact pre
  | approve _ n => exact pre.approve n.isLt
  | transferFrom _ _ _ => exact pre.transferFrom

end FormalEVM.DSL.Examples.Token
