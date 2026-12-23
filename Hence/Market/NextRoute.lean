import Hence.Market.NextSwap

/-! Forecast every routed trade from the current ledger, including the
    registry lookup and the downstream pool call when the route needs them. -/
namespace Hence.Market.Replay.Next
open IR.Auto IR.Auto.ServiceReplay World World.Execution
attribute [local irreducible] run project Route.Costed.execute
set_option maxHeartbeats 500000
set_option maxRecDepth 30000

def routeRows := Operation.all.filter fun
  | .routed .. => true
  | _ => false

/-- Compute the ABI selectors once for admission and forecasting. -/
private def routeTags := routeRows.map fun op => (op.row.tag,op)

def routeRow (f : Frame) := routeTags.lookup (IR.Region.sig (Pure.input f))

theorem routeRow.tag {op : Operation} {f : Frame} (found : routeRow f = some op) :
    IR.Region.sig (Pure.input f) = op.row.tag := by
  unfold routeRow at found
  obtain ⟨xs,ys,eq,_⟩ := List.lookup_eq_some_iff.mp found
  have mem : (IR.Region.sig (Pure.input f),op) ∈ routeTags := by rw [eq]; simp
  obtain ⟨x,_,same⟩ := List.mem_map.mp mem
  exact (congrArg Prod.fst same).symm.trans
    (congrArg (fun o : Operation => o.row.tag) (congrArg Prod.snd same))

def evaluateRoute (live : LP.Scope) (j : State) (f : Frame) : Option (Option Outcome) :=
  (routeRow f).bind fun
    | .routed k => some (Route.Costed.execute k (pool live j f (projected j f)) f)
    | _ => none

theorem projectedRoute {live : LP.Scope} {j : State} {f : Frame} {s : DSL.State}
    (h : Ready live j f s) (k : Route.Kind) :
    Route.Costed.execute k (pool live j f s) f =
      Route.Costed.execute k (pool live j f (projected j f)) f := by
  simp only [Route.Costed.execute,Route.Costed.beginAt,Route.Costed.body,pool,
    projectedToken h,projectedFactory h]

private theorem exactRoute {live : LP.Scope} {j : State} {f : Frame} {s : DSL.State}
    {r : Option Outcome} (h : Ready live j f s) (pass : evaluateRoute live j f = some r) :
    run j f = r := by
  unfold evaluateRoute at pass
  obtain ⟨op,found,done⟩ := Option.bind_eq_some_iff.mp pass
  cases op with
  | routed k =>
    have hit := Operation.hit (x := .routed k) (i := Pure.input f)
      (routeRow.tag found)
    exact (h.metered.route k hit).trans ((projectedRoute h k).trans (Option.some.inj done))
  | _ => contradiction

def route (who : List Nat) (owner : Address) (k : State) (i : Request) :=
  runForecast (evaluateRoute (fun a b => (a,b) ∈ AddressBook.pairs who)) who owner k i

def Routes (who : List Nat) (owner : Address) (k : State) : Prop :=
  Forecast (evaluateRoute (fun a b => (a,b) ∈ AddressBook.pairs who)) who owner k

theorem routes {who : List Nat} {owner : Address} {k : State} {s : DSL.State}
    (img : k.ledger.code owner = code) (native : World.Calls.precompile owner = false)
    (valid : DSL.Exchange.Valid s) (clean : DSL.Ambient.Clean s)
    (rep : Exchange.Represents (fun a b => (a,b) ∈ AddressBook.pairs who) (project k owner) s)
    (sep : LP.Separate (fun a b => (a,b) ∈ AddressBook.pairs who)) :
    Routes who owner k :=
  forecasted img native valid clean rep sep exactRoute

end Hence.Market.Replay.Next
