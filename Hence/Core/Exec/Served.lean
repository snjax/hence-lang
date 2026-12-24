import Hence.Core.Exec.Verify
import Hence.Core.Exec.Serve

/-! The command that takes the certificate of a library into the proof of the contract that asks it. -/
namespace Hence.Core

/-- A number in the arguments of a method, for people. -/
def Exec.Num.text : Exec.Num → String
  | .lit n => if 2^16 ≤ n ∧ 2^n.log2 = n then s!"2^{n.log2}" else toString n
  | .arg i => s!"a{i}"
  | .op o a b =>
    let sign := match o with
      | .add => "+" | .sub => "-" | .mul => "*" | .div => "/" | .mod => "%" | .pow => "^" | .min => "min" | .max => "max"
    s!"({a.text} {sign} {b.text})"
  | e => s!"({reprStr e})"

/-- The conditions of a law, for people. -/
def Exec.Law.texts : Exec.Law → List String
  | .yes => []
  | .and a b => a.texts ++ b.texts
  | .rel r a b => [s!"{a.text} {match r with | .le => "<=" | .lt => "<" | .eq => "="} {b.text}"]
  | l => [reprStr l]

namespace Verify
open Lean Meta Elab Command Term

private def helpsType : Expr := toTypeExpr (List Exec.Help)

/-- The constraint of a method has a greatest solution that fits the answer. The unknowns are its arguments. -/
private def solvable (k : Nat) (g : MVarId) : Tactic.TacticM Unit := do
  let mut g := g
  for _ in [0:k] do
    let [next] ← g.applyConst ``Exec.listed_cons | throwError "the arguments"
    let (_,next) ← next.introN 2
    g := next
  let [next] ← g.applyConst ``Exec.listed_nil | throwError "the arguments"
  let (law,next) ← next.intro1
  let some (law,next) ← simpFact next law false laws_ | return
  let some next ← simpGoal next false laws_ | return
  let some next ← scatter next law | return
  arith next

/-- `core_helps h for p from l at text` proves `h : p.Aided h.list`: what the bytes of the library `l` compute is
known at every place of `p` that asks it. `l` is the certificate of a library, and `text` a hint file with the places
in the code. Nothing here is a premise. -/
elab "core_helps " name:ident " for " pkg:ident " from " lib:ident " at " text:ident : command =>
  liftTermElabM <| unhurried do
  let root := (← getCurrNamespace) ++ name.getId
  let E := Expr.const (← realizeGlobalConstNoOverloadWithInfo pkg) []
  let P ← evalAs Package (.const ``Package []) E
  let lib ← realizeGlobalConstNoOverloadWithInfo lib
  let (``Library,#[_,Q',N']) := (← getConstInfo lib).type.getAppFnArgs | throwError "{lib} is not the certificate of a library"
  let Q ← evalAs Package (.const ``Package []) Q'
  let N ← evalAs Exec.Needs (.const ``Exec.Needs []) N'
  let hint ← evalAs String (.const ``String []) (.const (← realizeGlobalConstNoOverloadWithInfo text) [])
  let read {α : Type} (x : Except String α) : TermElabM α := match x with
    | .ok a => return a
    | .error e => throwErrorAt text "the calls of a library cannot be read: {e}"
  let (asks,tops) := (← read (Exec.Hint.asks hint),← read (Exec.Hint.beyond hint))
  let refuse {α : Type} (pc : Nat) (goal : String) (why : MessageData) : TermElabM α := do
    Debt.say {reason := "callee", method := none, path := "", pc, goal, contract := Q.spec.name} name why
    throwErrorAt name "the library does not serve this contract"
  let mut known : List (String × Name × Name) := []
  let mut helps : Array Exec.Help := #[]
  let mut proofs : Array (Expr × Expr) := #[]
  for ((pc,sig),i) in asks.zipIdx do
    let some L := P.libraries.find? (·.calls.contains pc) | refuse pc "the package names every place that asks a library" m!"no library is named for the call at pc {pc}"
    unless L.runtime = Q.runtime do
      refuse pc s!"the library at {L.address} has the bytes of {Q.spec.name}" m!"the call at pc {pc} asks for other bytes than those of {Q.spec.name}"
    let some m := Q.spec.methods.find? (·.canonical == sig) | refuse pc s!"{Q.spec.name} has the method {sig}" m!"the library {Q.spec.name} has no method {sig}"
    let some h := Exec.Help.of Q N m pc L.address
      | refuse pc s!"{sig} returns the greatest solution of its constraint" m!"{sig} of {Q.spec.name} has no form that a caller could use"
    let (method,fact) ← match known.lookup sig with
      | some x => pure x
      | none => do
        let some top := tops.lookup sig | refuse pc s!"a number above every result of {sig}" m!"the hints name no number above the results of {sig}"
        let some (p,n) := Exec.Problem.of m.inputs.length 0 m.body | throwError "{sig}"
        let method := root ++ (`method).appendIndexAfter known.length
        let fact := root ++ (`solvable).appendIndexAfter known.length
        let M ← define method (.const ``Spec.Method []) (toExpr m)
        let (law,owed) := (Exec.Needs.law N m,p.fits top n)
        let k := m.inputs.length
        let all ← withLocalDeclD `args (toTypeExpr (List Nat)) fun args => do
          let size ← mkEq (← mkAppM ``List.length #[args]) (mkNatLit k)
          let small ← withLocalDeclD `a (.const ``Nat []) fun a => do
            withLocalDeclD `m (← mkAppM ``Membership.mem #[args,a]) fun h => do
              mkForallFVars #[a,h] (← mkAppM ``LT.lt #[a,.const ``EVM.modulus []])
          let holds := fun (l : Exec.Law) => mkApp3 (.const ``Exec.Law.holds []) args (mkNatLit 0) (toExpr l)
          mkForallFVars #[args] (← mkArrow size (← mkArrow small (← mkArrow (holds law) (holds owed))))
        try budget <| solve (fact ++ `numbers) all (solvable k)
        catch e => refuse pc s!"the constraint of {sig} has a solution that fits its answer" m!"{sig} of {Q.spec.name}: {e.toMessageData}"
        prove (fact ++ `poses) (← mkEq (mkAppN (.const ``Exec.Needs.poses []) #[N',M,toExpr top,toExpr law,toExpr owed]) (.const ``Bool.true []))
          (← `(by native_decide))
        prove fact (mkApp3 (.const ``Exec.Needs.Solvable []) N' M (toExpr top))
          (← `(Exec.Needs.Solvable.of $(global (fact ++ `poses)) $(global (fact ++ `numbers))))
        known := (sig,method,fact) :: known
        pure (method,fact)
    let help ← define (root ++ (`help).appendIndexAfter i) (.const ``Exec.Help []) (toExpr h)
    let part := root ++ (`right).appendIndexAfter i
    let fits := part ++ `fits
    prove fits (← mkEq (mkAppN (.const ``Package.fits []) #[E,Q',N',.const method [],help]) (.const ``Bool.true [])) (← `(by native_decide))
    let served ← mkAppM ``Library.serves #[.const lib [],.const fact [],.const fits []]
    theorem_ part (← inferType served) served
    helps := helps.push h
    proofs := proofs.push (help,.const part [])
  let list ← define (root ++ `list) helpsType (toExpr helps.toList)
  try prove (root ++ `places) (← mkEq (mkApp2 (.const ``Package.helped []) E list) (.const ``Bool.true [])) (← `(by native_decide))
  catch _ => refuse 0 "every place that asks a library is known" m!"the package names a call of a library that its hints do not explain"
  let one := Expr.const ``Exec.Help []
  let holds ← withLocalDeclD `h one fun h => do
    let of ← match proofs[0]? with
      | some (help,proof) => pure ((← inferType proof).replace fun e => if e == help then some h else none)
      | none => pure (.const ``True [])
    mkLambdaFVars #[h] of
  let (tree,all) := every one holds proofs
  let right ← everyOf one holds list tree all
  theorem_ (root ++ `all) (← inferType right) right
  prove root (mkApp2 (.const ``Package.Aided []) E list) (← `(Package.Aided.of $(global (root ++ `places)) $(global (root ++ `all))))
  audit root

def hexOf (bs : EVM.Bytes) : String :=
  let digit := fun (n : UInt8) => "0123456789abcdef".toList[n.toNat]!
  .ofList (bs.flatMap fun b => [digit (b / 16),digit (b % 16)])

/-- What the certificate of a library says: its source, its package, its creation code and the bounds of its arguments. -/
structure Shared where
  source : String
  package : Package
  creation : EVM.Bytes
  needs : Exec.Needs

/-- `n.created` says which creation code installs the library `n`. -/
def libraryOf (n : Name) : MetaM Shared := do
  let (``Library,#[source,Q,N]) := (← getConstInfo n).type.getAppFnArgs | throwError "{n} is not the certificate of a library"
  let created := n.getPrefix ++ `created
  let (``Package.Built,#[Q',init,_]) := (← getConstInfo created).type.getAppFnArgs | throwError "{created} is not about a creation"
  unless Q' == Q do throwError "{created} is about another package"
  audit created
  return ⟨← evalAs String (.const ``String []) source,← evalAs Package (.const ``Package []) Q,
    ← evalAs EVM.Bytes (.const ``EVM.Bytes []) init,← evalAs Exec.Needs (.const ``Exec.Needs []) N⟩

/-- The libraries of a package for its report. The bounds say for which arguments the bytes were proved. -/
def librariesJson (known : List Shared) (P : Package) : MetaM (List Json) :=
  P.libraries.mapM fun L => do
    let some ⟨source,Q,creation,N⟩ := known.find? (·.package.runtime = L.runtime) | throwError "a library of {P.spec.name} has no certificate"
    let methods := Q.spec.methods.map fun m => Json.mkObj [("signature",m.canonical),
      ("gas",(Q.gas.lookup m.canonical).getD 0),("bounds",toJson ((Exec.Needs.law N m).texts))]
    return Json.mkObj [("contract",P.spec.name),("name",Q.spec.name),("address",hexOf ((EVM.write 32 L.address).drop 12)),("source",source),
      ("creation",hexOf creation),("runtime",hexOf L.runtime),("calls",L.calls.length),("methods",.arr methods.toArray)]

end Verify
end Hence.Core
