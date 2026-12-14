import FormalEVM.Market.Liquidity.Core

/-! The interpreted model for each completed transaction is exactly the
    declarative service, including pre-guard rejections and trace ordering. -/
namespace FormalEVM.Market.Liquidity
open World World.Execution
open FormalEVM.Token (arg)
open DSL.Service (Answer)
open DSL.Exchange.Full (program)
open DSL.Exchange.Full.Liquidity (add_guarded_iff remove_guarded_iff)
set_option maxHeartbeats 500000
set_option maxRecDepth 48000

abbrev Relation := List Answer → DSL.Service.Outcome → DSL.State → Prop

def Conforms (o : Origin) (rel : Relation) : Option Outcome → Prop
  | none => Unsupported o
  | some a => (a.pending = o.entry ∧ a.exit = .exception ∧ a.gasLeft = 0) ∨
      ∃ rs calls r t events,
        Seen o rs calls a.observed ∧ rel rs ⟨r,calls ++ events⟩ t ∧ Agrees o r t events a

def supplyService (o : Origin) (p : Process) (lock : Bool) : Relation :=
  program.guardedAdmits lock (addOn o p) (.named "addLiquidity")
    (Exchange.ambient p.journal p.env)
    {sender := holder p,args := [arg (input p) 4,arg (input p) 36,arg (input p) 68],
      read := o.source,static := p.env.readOnly}

def redeemService (o : Origin) (p : Process) (lock : Bool) : Relation :=
  program.guardedAdmits lock (removeOn o p) (.named "removeLiquidity")
    (Exchange.ambient p.journal p.env)
    {sender := holder p,args :=
      [arg (input p) 4,arg (input p) 36,arg (input p) 68,arg (input p) 100],
      read := o.source,static := p.env.readOnly}

variable {o : Origin} {p : Process} {lock : Bool} {out : Option Outcome}

theorem Handles.conforms {rel : Relation} {model : Model}
    (h : Handles o [] [] model out)
    (correct : ∀ rs a t, rel rs a t ↔ model rs = some (a,t)) :
    Conforms o rel out := by
  cases out with
  | none => exact h
  | some a =>
    rcases h with fail|⟨rs,calls,observed,r,t,events,seen,obs,eq,agree⟩
    · exact Or.inl fail
    simp only [List.nil_append] at obs eq
    exact Or.inr ⟨rs,calls,r,t,events,obs.symm ▸ seen,(correct _ _ _).mpr eq,agree⟩

theorem Start.issue (h : Start o p) (clean : DSL.Ambient.Clean o.source)
    (hnd : Handles o [] [] (addSpec o p lock) out) :
    Conforms o (supplyService o p lock) out :=
  hnd.conforms fun _ _ _ => add_guarded_iff h.funds clean h.valid p.env.sender.isLt
    (EVM.read_lt 32 _) (EVM.read_lt 32 _) (EVM.read_lt 32 _)

theorem Start.burn (h : Start o p) (clean : DSL.Ambient.Clean o.source)
    (hnd : Handles o [] [] (removeSpec o p lock) out) :
    Conforms o (redeemService o p lock) out :=
  hnd.conforms fun _ _ _ => remove_guarded_iff h.funds clean h.valid p.env.sender.isLt
    (EVM.read_lt 32 _) (EVM.read_lt 32 _) (EVM.read_lt 32 _) (EVM.read_lt 32 _)

end FormalEVM.Market.Liquidity
