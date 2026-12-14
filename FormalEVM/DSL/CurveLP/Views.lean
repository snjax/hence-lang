import FormalEVM.DSL.CurveLP.State

namespace FormalEVM.DSL.CurveLP

inductive View where
  | minter | decimals | totalSupply | balanceOf (owner : Nat) | allowance (owner spender : Nat)
  deriving Repr, DecidableEq

def View.method : View → String
  | .minter => "minter"
  | .decimals => "decimals"
  | .totalSupply => "totalSupply"
  | .balanceOf _ => "balanceOf"
  | .allowance .. => "allowance"

def View.args : View → List Nat
  | .balanceOf owner => [owner]
  | .allowance owner spender => [owner,spender]
  | _ => []

def View.value (s : State) : View → Nat
  | .minter => CurveLP.minter s
  | .decimals => precision s
  | .totalSupply => LP.supply s
  | .balanceOf owner => LP.balance s owner
  | .allowance owner spender => LP.allowance s owner spender

def View.Valid (v : View) : Prop := ∀ a ∈ v.args, a < 2^160

variable {s t : State} {caller : Nat} {static : Bool} {out : Outcome} {v : View}

theorem View.fits (v : View) (h : CurveLP.Valid s) : v.value s < 2^256 := by
  cases v with
  | minter => exact Nat.lt_trans h.issuer (by decide)
  | decimals => exact Nat.lt_of_le_of_lt h.digits (by decide)
  | totalSupply => exact h.lp.fits
  | balanceOf a => exact h.lp.balance a
  | allowance a b => exact h.lp.limits a b

private theorem read_exec (h : Valid s) (args : v.Valid) (caller : Nat) (static : Bool) :
    ∃ m, contract.method v.method = some m ∧
      m.execute {sender := caller,args := v.args,read := s,static} [] =
        some {result := .success (v.value s)} := by
  have bound := v.fits h
  have admin := h.issuer
  cases v <;> refine ⟨_,rfl,?_⟩ <;>
    simp [View.Valid,View.args,View.value,LP.supply,LP.balance,LP.allowance,precision,minter]
      at args bound admin <;>
    simp [Method.execute,Signature.accepts,Ty.fits,View.args,View.value,LP.read,
      Frame.close,underfunded,Method.outputValue,Expr.output,Expr.eval,
      LP.supply,LP.balance,LP.allowance,minter,precision] <;> grind

theorem view_iff (h : Valid s) (sender : caller < 2^160) (args : v.Valid) :
    contract.admits v.method {sender := caller,args := v.args,read := s,static} [] out t ↔
    out = ⟨.success (v.value s),[]⟩ ∧ t = s := by
  obtain ⟨m,look,run⟩ := read_exec h args caller static
  have frame : Equations [] s t ↔ t = s := by
    constructor
    · exact fun eq => funext fun k => eq.frame (by simp)
    · rintro rfl k; simp [equation,Equation.holds]
  have pre := h.pre
  simp [Contract.admits,valid,Ty.fits,sender,pre,look,run,Plan.realizes,frame]
  grind

end FormalEVM.DSL.CurveLP
