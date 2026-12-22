import Hence.Market.NextRoute
import Hence.Market.Exact.Progress
import Hence.World.CodeSuffix

/-! An input-only admission check for routed calls with dynamic peers.
    Unlike the static leaf rules, this can execute a concrete EVM prefix,
    including earlier children, or the entire call if it halts early. -/
namespace Hence.Market.Replay.Next
open IR.Auto IR.Auto.ServiceReplay World World.Execution
attribute [local irreducible] run project continueAt Route.Costed.execute
set_option maxRecDepth 30000
set_option maxHeartbeats 500000

def checkRoute (who : List Nat) (owner : Address) (k : State) (i : Request) : Bool :=
  eligible who owner k i && (routeRow i.frame).any fun
    | .routed _ => Coverage.Suffix.checks 1024 (i.credit k) i.frame
    | _ => false

def Routed (who : List Nat) (owner : Address) (k : State) : Prop :=
  ∀ i, checkRoute who owner k i = true →
    ∃ o, route who owner k i = some (some o) ∧
      driveJournal k [i] = some ([i.record k o],i.settle k o) ∧ Exact.Terminal (i.credit k) o

private theorem terminal {live : LP.Scope} {j : State} {f : Frame} {s : DSL.State}
    {kind : Route.Kind} {o : Outcome} (h : Ready live j f s) (hit : Operation.Hit (.routed kind) (Pure.input f))
    (ran : run j f = some o) : Exact.Terminal j o := by
  have checked := Route.checked kind (pool live j f s) f h.img h.direct rfl h.rep h.valid h.fit.balance
  have body : continueAt j f kind.pc = some o :=
    (hit.execution h.ordinary h.img).symm.trans ran
  simp only [pool,body,Route.Handles] at checked
  rcases checked with ⟨pending,exit,zero⟩ | ⟨_,_,_,r,_,_,_,_,_,agree⟩
  · exact .inr ⟨pending,.inr ⟨exit,zero⟩⟩
  cases r with
  | success ns => exact .inl ⟨_,agree.1⟩
  | failure why => exact .inr ⟨agree.1,agree.2.2.2.imp And.right And.right⟩

theorem routed {who : List Nat} {owner : Address} {k : State} {s : DSL.State}
    (img : k.ledger.code owner = code) (native : World.Calls.precompile owner = false)
    (valid : DSL.Exchange.Valid s) (clean : DSL.Ambient.Clean s)
    (rep : Exchange.Represents (fun a b => (a,b) ∈ AddressBook.pairs who) (project k owner) s)
    (sep : LP.Separate (fun a b => (a,b) ∈ AddressBook.pairs who)) :
    Routed who owner k := by
  intro i pass
  obtain ⟨ok,covered⟩ := Bool.and_eq_true_iff.mp pass
  obtain ⟨pay,h⟩ := readyOfEligible img native valid clean rep sep ok
  cases sel : routeRow i.frame with
  | none => simp only [sel,Option.any_none,Bool.false_eq_true] at covered
  | some op =>
    rw [sel,Option.any_some] at covered
    cases op with
    | routed kind =>
      have same := List.find?_some sel
      have hit := Operation.hit (x := .routed kind) (i := Pure.input i.frame) (eq_of_beq same)
      obtain ⟨o,ran⟩ := Coverage.Suffix.total (n:=1024) (j:=i.credit k) (f:=i.frame) covered
      have answer := ((h.metered.route kind hit).trans (projectedRoute h kind)).symm.trans ran
      refine ⟨o,?_,?_,terminal h hit ran⟩
      · simp only [route,runForecast,ok,↓reduceIte,evaluateRoute,sel,Option.bind_some,answer]
      · simp [driveJournal,pay,ran]
    | _ => contradiction

end Hence.Market.Replay.Next
