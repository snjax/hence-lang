import FormalEVM.DSL.ThreePool.Assets
import FormalEVM.DSL.Fixed.Trace
import FormalEVM.DSL.CurveLP.Boot
import FormalEVM.DSL.CurveLP.Ledger
import FormalEVM.DSL.CurveLP.Views

namespace FormalEVM.DSL.ThreePool.Tokens
open CurveLP

/-- Calls from the pool to one of its assets, including its LP token. -/
inductive Op where
  | balance (a : Nat)
  | supply
  | transfer (to n : Nat)
  | transferFrom (src dst n : Nat)
  | mint (to n : Nat)
  | burn (fromAddr n : Nat)
  deriving DecidableEq, Repr

def Op.request (target : Nat) : Op → Fixed.Request
  | .balance a => ⟨target,Assets.balanceOf,[a]⟩
  | .supply => ⟨target,Assets.totalSupply,[]⟩
  | .transfer a n => ⟨target,Assets.transfer,[a,n]⟩
  | .transferFrom a b n => ⟨target,Assets.transferFrom,[a,b,n]⟩
  | .mint a n => ⟨target,Assets.issue,[a,n]⟩
  | .burn a n => ⟨target,Assets.redeem,[a,n]⟩

private def choose (req : Fixed.Request) : Option Op :=
  match req.method.name,req.args with
    | "balanceOf",[a] => some (Op.balance a)
    | "totalSupply",[] => some .supply
    | "transfer",[a,n] => some (.transfer a n)
    | "transferFrom",[a,b,n] => some (.transferFrom a b n)
    | "mint",[a,n] => some (.mint a n)
    | "burnFrom",[a,n] => some (.burn a n)
    | _,_ => none

def decode (req : Fixed.Request) : Option Op :=
  match choose req with
  | none => none
  | some op =>
    if op.request req.target = req ∧ req.method.accepts req.args = true then some op else none

def Op.result (s : State) (caller : Nat) : Op → Outcome × State
  | .balance a => (⟨.success (LP.balance s a),[]⟩,s)
  | .supply => (⟨.success (LP.supply s),[]⟩,s)
  | .transfer a n => LP.sendResult s caller a n false
  | .transferFrom a b n => delegatedResult s a b caller n false
  | .mint a n => mintResult s caller a n false
  | .burn a n => burnResult s caller a n false

def Admits (s : State) (caller : Nat) (req : Fixed.Request) (o : Outcome) (t : State) : Prop :=
  contract.admits req.method.name
    {sender := caller, args := req.args, read := s, static := req.method.view} [] o t

variable {s t : State} {caller target : Nat} {req : Fixed.Request} {op : Op} {o : Outcome}

theorem decoded (ok : decode req = some op) :
    op.request req.target = req ∧ req.method.accepts req.args = true := by
  unfold decode at ok
  split at ok
  · contradiction
  · split at ok
    · cases Option.some.inj ok
      assumption
    · contradiction

theorem Op.admits (v : Valid s) (who : caller < 2^160)
    (args : (op.request target).method.accepts (op.request target).args = true) :
    Admits s caller (op.request target) o t ↔ (o,t) = op.result s caller := by
  cases op with
  | supply =>
    have h := view_iff (v := .totalSupply) (out := o) (t := t) (static := true)
      v who (by simp [View.Valid,View.args])
    exact h.trans (by simp [Op.result, View.value])
  | balance a =>
    change (decide (a < 2^160) && true) = true at args
    have h := view_iff (v := .balanceOf a) (out := o) (t := t) (static := true)
      v who (by simpa [View.Valid,View.args] using args)
    exact h.trans (by simp [Op.result, View.value])
  | transfer a n =>
    change (decide (a < 2^160) && (decide (n < 2^256) && true)) = true at args
    simp at args
    exact transfer_iff v who args.1 args.2
  | transferFrom a b n =>
    change (decide (a < 2^160) && (decide (b < 2^160) && (decide (n < 2^256) && true))) = true at args
    simp at args
    exact transferFrom_iff v who args.1 args.2.1 args.2.2
  | mint a n =>
    change (decide (a < 2^160) && (decide (n < 2^256) && true)) = true at args
    simp at args
    exact mint_iff v who args.1 args.2
  | burn a n =>
    change (decide (a < 2^160) && (decide (n < 2^256) && true)) = true at args
    simp at args
    exact burnFrom_iff v who args.1 args.2

theorem admitted (v : Valid s) (who : caller < 2^160) (ok : decode req = some op) :
    Admits s caller req o t ↔ (o,t) = op.result s caller := by
  obtain ⟨same,args⟩ := decoded ok
  have h := Op.admits (op := op) (target := req.target) (o := o) (t := t)
    v who (by rw [same]; exact args)
  rwa [same] at h

private theorem sendValid (v : Valid s) (src dst n : Nat) :
    Valid (LP.sendResult s src dst n false).2 := by
  unfold LP.sendResult
  split
  · exact v
  · exact v.transfer dst (by omega)

theorem Op.preserves (v : Valid s) (caller : Nat) (op : Op) :
    Valid (op.result s caller).2 := by
  cases op with
  | supply | balance _ => exact v
  | transfer a n => exact sendValid v caller a n
  | transferFrom a b n =>
    simp only [result,delegatedResult]
    split
    · exact sendValid v a b n
    · simp only [LP.spendResult,Bool.false_eq_true,ite_false]
      split
      · exact v
      · split
        · exact v
        · exact v.spend b caller (by omega)
  | mint a n =>
    simp only [result,mintResult]
    split
    · exact v
    · exact v.mint a (by omega)
  | burn a n =>
    simp only [result,burnResult]
    split
    · exact v
    · exact v.burn (by omega)

end FormalEVM.DSL.ThreePool.Tokens
