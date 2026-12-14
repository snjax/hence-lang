import FormalEVM.Market.Advance
import FormalEVM.Market.Direct.Run
import FormalEVM.Market.Route.Run

namespace FormalEVM.Market
open World World.Execution
open DSL.Exchange.Full (program)
open DSL.Exchange.Full.Liquidity (Trace)
open Liquidity (Origin Seen Model Unsupported)
set_option maxRecDepth 24000
set_option maxHeartbeats 500000

/-- Each family has a different event format. Its own Agrees predicate
    also relates return bytes, the pool state and its transient guard. -/
abbrev CheckReceipt := Origin → DSL.Service.Return → DSL.State → Trace → Outcome → Prop

def Relates (check : CheckReceipt) : Prop :=
  ∀ o r t events a, check o r t events a →
    match r with
    | .failure _ => a.pending = o.entry
    | .success ns => a.exit = .returned (ns.flatMap (EVM.write 32)) ∧
        DSL.Exchange.Valid t ∧ Exchange.Represents o.scope (project a.pending o.pool) t

theorem directReceipt : Relates Direct.Agrees := by
  intro o r t events a proof
  cases r with
  | failure => exact proof.1
  | success => exact ⟨proof.1,proof.2.2.1,proof.2.2.2.1⟩

theorem routeReceipt : Relates Route.Agrees := by
  intro o r t events a proof
  cases r with
  | failure => exact proof.1
  | success => exact ⟨proof.1,proof.2.2.1,proof.2.2.2.1⟩

theorem liquidityReceipt : Relates Liquidity.Agrees := by
  intro o r t events a proof
  cases r with
  | failure => exact proof.1
  | success => exact ⟨proof.1,proof.2.1,proof.2.2.1⟩

def pool (live : LP.Scope) (j : State) (f : Frame) (s : DSL.State) : Origin :=
  ⟨j,f.owner,live,s⟩

def service (o : Origin) (f : Frame) (target : DSL.Service.Target) (xs : List Nat) (guard : Bool) :=
  program.guardedAdmits false guard target (Exchange.ambient o.entry f) (request f o.source xs)

def Settled (o : Origin) (f : Frame) (target : DSL.Service.Target) (xs : List Nat)
    (guard : Bool) (check : CheckReceipt) : Option Outcome → Prop
  | none => Unsupported o
  | some a => (a.pending = o.entry ∧ a.exit = .exception ∧ a.gasLeft = 0) ∨
    ∃ rs calls r t events, Seen o rs calls a.observed ∧
      service o f target xs guard rs ⟨r,calls ++ events⟩ t ∧ check o r t events a

variable {o : Origin} {f : Frame} {target : DSL.Service.Target} {xs : List Nat}
  {guard : Bool} {model : Model} {result : Option Outcome}

def Equivalent (o : Origin) (f : Frame) (target : DSL.Service.Target) (xs : List Nat)
    (guard : Bool) (model : Model) :=
  ∀ rs out t, service o f target xs guard rs out t ↔ model rs = some (out,t)

theorem Direct.Handles.settled (h : Direct.Handles o [] [] model result)
    (eq : Equivalent o f target xs guard model) : Settled o f target xs guard Direct.Agrees result := by
  cases result with
  | none => exact h
  | some a =>
    rcases h with fault | ⟨rs,calls,obs,r,t,events,seen,observed,step,done⟩
    · exact .inl fault
    simp only [List.nil_append] at observed step
    subst obs
    exact .inr ⟨rs,calls,r,t,events,seen,(eq _ _ _).mpr step,done⟩

theorem Route.Handles.settled (h : Route.Handles o [] [] model result)
    (eq : Equivalent o f target xs guard model) : Settled o f target xs guard Route.Agrees result := by
  cases result with
  | none => exact h
  | some a =>
    rcases h with fault | ⟨rs,calls,obs,r,t,events,seen,observed,step,done⟩
    · exact .inl fault
    simp only [List.nil_append] at observed step
    subst obs
    exact .inr ⟨rs,calls,r,t,events,seen,(eq _ _ _).mpr step,done⟩

theorem Settled.advances {live : LP.Scope} {j : State} {s : DSL.State} {a : Outcome}
    {check : CheckReceipt} (result : Settled (pool live j f s) f target xs guard check (run j f))
    (rel : Relates check) (h : Ready live j f s) (ran : run j f = some a)
    (routed : IR.ServiceRoute.route program (Pure.input f) = (target,xs))
    (keep : Bool) : Advances live j f s a keep := by
  rw [ran] at result
  rcases result with bad | ⟨rs,calls,r,t,events,_,spec,done⟩
  · exact h.unchanged (congrArg (fun b : State => b.ledger) bad.1) keep
  have post := rel _ _ _ _ _ done
  cases r with
  | failure => exact h.unchanged (congrArg (fun b : State => b.ledger) post) keep
  | success ns =>
    exact h.success (guard:=guard) (rs:=rs) (ns:=ns) (tr:=calls ++ events) (t:=t)
      routed spec post.1 post.2.1 post.2.2 keep

end FormalEVM.Market
