import Hence.Theory
import Hence.Core.Theory.Refuted
open Hence.Core Hence.Core.Spec Hence.Core.Refute

/-! Words that only some statements of test_refute.py need. -/
variable {p : Hence.Core.Spec}
/-- The state before the last call. -/
def Hence.Core.Spec.Life.before [M : Model p] (h : Life p) : M.State := M.view ((h.calls.dropLast.getLast?.map (·.result.state)).getD h.first.state)
/-- All prices that other contracts have answered. -/
def Hence.Core.Spec.Life.prices (h : Life p) : List Nat := h.calls.flatMap fun c => c.acts.flatMap fun x => match x.request, x.reply with
  | .call _ _ sig _ _, .returned vs => if sig.name = "price" then vs else []
  | _, _ => []
def Hence.Core.Spec.Life.price (h : Life p) : Nat := h.prices.headD 0
def Hence.Core.Spec.Life.time (h : Life p) : Nat := (h.calls.getLast?.map (·.ctx.time)).getD h.creator.time

/-- The ether that the group gets in all calls and in those that come in meanwhile, also together with a call, less what it pays. -/
def Hence.Core.Spec.Life.ether (h : Life p) (G : Group) : Int :=
  let one (e : Entered) : Int := (e.acts.map fun x => match x.request with
    | .call a v _ _ _ | .send a v _ => if a ∈ G then (v : Int) else 0
    | _ => 0).sum - if e.ctx.sender ∈ G then (e.ctx.value : Int) else 0
  (h.calls.map fun c => one c.toEntered + (c.inside.map one).sum).sum

/-- The story with one number changed: that follows from the rest: a result, a state, or a call that
came in meanwhile. -/
def Hence.Core.Refute.Story.altered (t : Story) : List Story := t.entries.zipIdx.flatMap fun (e,i) =>
  let put (e' : Entry) : Story := {t with entries := t.entries.set i e'}
  let each (xs : List Nat) (f : List Nat → Entry) : List Story := (List.range xs.length).map fun k => put (f (xs.set k (xs[k]?.getD 0 + 1)))
  each e.values (fun ys => {e with values := ys}) ++
  -- The calls that came in meanwhile: without them, with one wei more, and with another state after them.
  (if e.inside.isEmpty then [] else [put {e with inside := []},
    put {e with inside := e.inside.map (·.map fun d => {d with ctx := {d.ctx with value := d.ctx.value + 1}})},
    put {e with inside := e.inside.map (·.map fun d => {d with after := d.after.map fun (k,n) => (k,n+1)})}]) ++
  (List.range e.after.length).map fun k => put {e with after := e.after.set k (((e.after[k]?.map (·.1)).getD ("",[])),(e.after[k]?.map (·.2)).getD 0 + 1)}

/-- The story with another argument or another caller. Some of these are true ones as well: anybody can call a method that takes from
nobody, and a trade that pays 2 also accepts 1 as the least amount. So not all of them are refused. -/
def Hence.Core.Refute.Story.varied (t : Story) : List Story := t.entries.zipIdx.flatMap fun (e,i) =>
  let put (e' : Entry) : Story := {t with entries := t.entries.set i e'}
  (match e.input with
    | .method s xs => (List.range xs.length).map fun k => put {e with input := .method s (xs.set k (xs[k]?.getD 0 + 1))}
    | _ => []) ++ [put {e with ctx := {e.ctx with sender := e.ctx.sender + 1}}]

/-- The scene with one thing changed: a result or a state with another number, a call that happens at another time, or one of the
calls between the contracts left out. -/
def Hence.Core.Refute.Scene.altered : Scene → List Scene
  | .nil => []
  | .step k e inner rest =>
    ((List.range e.values.length).map fun i => .step k {e with values := e.values.set i (e.values[i]?.getD 0 + 1)} inner rest) ++
    ((List.range e.after.length).map fun i => .step k {e with after := e.after.set i (((e.after[i]?.map (·.1)).getD ("",[])),(e.after[i]?.map (·.2)).getD 0 + 1)} inner rest) ++
    (match inner with
      | .nil => []
      | .step j d a b => [.step k e (Scene.nil) rest,.step k e b rest,.step k e (.step j {d with ctx := {d.ctx with time := d.ctx.time + 1}} a b) rest,
          .step k e (.step j {d with ctx := {d.ctx with sender := d.ctx.sender + 1}} a b) rest,
          -- As if somebody had made this call before.
          .step j d a (.step k e b rest)]) ++
    inner.altered.map (fun c => .step k e c rest) ++ rest.altered.map fun c => .step k e inner c
def Hence.Core.Refute.Saga.altered (t : Saga) : List Saga := t.scene.altered.map fun c => {t with scene := c}
