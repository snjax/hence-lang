import Hence.Core.Refute.Command
import Hence.Core.Spec.Import
import Hence.Core.Spec.Property
open Hence.Core Hence.Core.Spec Hence.Core.Refute Hence.Core.Spec.Import
open Lean Elab Command in
elab "hence_import " x:ident " from " f:str : command => do
  match parseFiles (← readFiles f.getString) with
  | .ok (p,_) => liftCoreM <| addAndCompile <| .defnDecl {name := x.getId, levelParams := [], type := .const ``Hence.Core.Spec [], value := toExpr p, hints := .abbrev, safety := .safe}
  | .error (f,l,e) => throwError "{f}: line {l}: {e}"

/-- What the group has got from the contract minus what it has paid, in one asset. Ether is the asset zero. -/
def Hence.Core.Spec.Call.out (g : List Nat) (asset : Nat) (c : Call) : Int :=
  let one (x : Act) : Int := match x.request with
    | .call a _ sig args _ => if a ≠ asset then 0 else match sig.name, args with
      | "transfer", [to,n] => if g.contains to then n else 0
      | "transferFrom", [a,b,n] => (if g.contains b then (n : Int) else 0) - (if g.contains a then n else 0)
      | _, _ => 0
    | .send to n => if asset = 0 ∧ g.contains to then n else 0
    | _ => 0
  (c.acts.map one).sum - if asset = 0 ∧ g.contains c.ctx.sender then c.ctx.value else 0
def out (g : List Nat) (asset : Nat) (cs : List Call) : Int := (cs.map (·.out g asset)).sum
