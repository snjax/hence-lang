import Hence.Theory
import Hence.Core.Refute.Command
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

/-- The story with one number changed: in the arguments, results, senders, amounts of ether, choices, answers and state. -/
def Hence.Core.Refute.Story.altered (t : Story) : List Story := t.entries.zipIdx.flatMap fun (e,i) =>
  let put (e' : Entry) : Story := {t with entries := t.entries.set i e'}
  let each (xs : List Nat) (f : List Nat → Entry) : List Story := (List.range xs.length).map fun k => put (f (xs.set k (xs[k]?.getD 0 + 1)))
  (match e.input with | .method s xs => each xs fun ys => {e with input := .method s ys} | _ => []) ++
  each e.values (fun ys => {e with values := ys}) ++ [put {e with ctx := {e.ctx with sender := e.ctx.sender + 1}}] ++
  (List.range e.after.length).map fun k => put {e with after := e.after.set k (((e.after[k]?.map (·.1)).getD ("",[])),(e.after[k]?.map (·.2)).getD 0 + 1)}
