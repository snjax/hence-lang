import FormalEVM.DSL.CurveLP.Assign
import FormalEVM.DSL.CurveLP.Issue

namespace FormalEVM.DSL.CurveLP
open Bounded (Bytes number number_lt)

def metadata (x y : Bytes) : Assignments :=
  [(.scalar "tokenName",x.length),(.scalar "tokenName$0",number 32 x),
   (.scalar "tokenName$1",number 32 (x.drop 32)),(.scalar "tokenSymbol",y.length),
   (.scalar "tokenSymbol$0",number 32 y)]

def renameArgs (x y : Bytes) := [x.length,number 32 x,number 32 (x.drop 32),y.length,number 32 y]

def ownerEffect (s : State) (r : Reply) := Effect.call (minter s) owner [] .abi .closed r

def renameResult (s : State) (caller : Nat) (x y : Bytes) (static : Bool) (r : Reply) :
    Outcome × State :=
  let trace := [ownerEffect s r]
  if r ≠ .returned caller then (⟨.failure .empty,trace⟩,s)
  else if static then (⟨.failure .staticViolation,trace⟩,s)
  else (⟨.success 0,trace⟩,relabel s x y)

variable {s t : State} {x y : Bytes} {caller : Nat} {out : Outcome}
    {static : Bool} {r : Reply}

theorem metadata_iff (v : Valid s) (name : x.length ≤ 64) (symbol : y.length ≤ 32) :
    (Equations (metadata x y).writes s t ∧ contract.invariant t) ↔ t = relabel s x y := by
  rw [Assignments.equivalent _ (by simp [metadata])]
  exact ⟨fun h => h.1,by rintro rfl; exact ⟨rfl,(v.relabel name symbol).pre⟩⟩

theorem rename_args (x y : Bytes) : rename.args [.text x,.text y] =
    if x.length ≤ 64 ∧ y.length ≤ 32 then some (renameArgs x y) else none := by
  by_cases a : x.length ≤ 64 <;> by_cases b : y.length ≤ 32 <;>
    simp [rename,Bounded.Action.args,Bounded.lower,Bounded.Input.lower,Bounded.Field.words,
      a,b,renameArgs]

theorem rename_accepts (name : x.length ≤ 64) (symbol : y.length ≤ 32) :
    rename.method.toSignature.accepts (renameArgs x y) = true := by
  have bound (bs : Bytes) : number 32 bs < 2^256 := number_lt 32 bs
  simp [renameArgs,rename,Signature.accepts,Ty.fits,List.replicate_succ,bound,
    Nat.lt_of_le_of_lt name (show 64 < 2^256 by decide),
    Nat.lt_of_le_of_lt symbol (show 32 < 2^256 by decide)]

set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

theorem set_name_iff (v : Valid s) (sender : caller < 2^160)
    (name : x.length ≤ 64) (symbol : y.length ≤ 32) :
    program.write "set_name" [.text x,.text y] {sender := caller,read := s,static} [r] out t ↔
      (out,t) = renameResult s caller x y static r := by
  have lookup : contract.method "set_name" = some rename.method := rfl
  have args : (program.writers.find? (·.method.name == "set_name")).bind
      (·.args [.text x,.text y]) = some (renameArgs x y) := by
    change rename.args _ = _
    simp [rename_args,name,symbol]
  unfold Bounded.Program.write
  rw [args]
  change contract.admits _ _ _ _ _ ↔ _
  simp only [Contract.admits,valid,Ty.fits,sender,decide_true,v.pre,lookup,
    Method.execute,rename_accepts name symbol]
  have eq := metadata_iff (t := t) v name symbol
  have funded := Assignments.funded (metadata x y) s
  simp [Assignments.writes,metadata] at eq funded
  have issuer := v.issuer
  unfold renameResult ownerEffect
  cases r
  case returned n =>
    by_cases clean : n < 2^160
    case neg =>
      have diff : n ≠ caller := by omega
      simp [rename,labels,title,ticker,Bounded.Field.assign,Bounded.Field.keys,
        List.foldlM,Frame.step,Frame.apply,enabled,Frame.interact,wireArgs,Expr.eval,Expr.output,
        Ty.fits,owner,issuerEq,issuer,clean,diff,Frame.fail,Frame.close,Plan.realizes,List.range_succ,
        List.zipWith] <;> simp [eq_comm]
    by_cases same : n = caller <;> cases static <;>
      simp [rename,labels,title,ticker,Bounded.Field.assign,Bounded.Field.keys,
        List.foldlM,Frame.step,Frame.apply,enabled,Frame.interact,wireArgs,Expr.eval,Expr.output,
        Ty.fits,owner,issuerEq,issuer,clean,same,sender,Frame.fail,Frame.close,Plan.realizes,
        List.range_succ,List.zipWith,Failure.fromNotice,Expr.key,Change.update,Method.outputValue,
        renameArgs,funded,eq] <;> simp [eq_comm]
  all_goals
    simp [rename,labels,title,ticker,Bounded.Field.assign,Bounded.Field.keys,
      List.foldlM,Frame.step,Frame.apply,enabled,Frame.interact,wireArgs,Expr.eval,Expr.output,
      Ty.fits,owner,issuerEq,issuer,Frame.fail,Frame.close,Plan.realizes,List.range_succ,
      List.zipWith] <;> simp [eq_comm]

end FormalEVM.DSL.CurveLP
