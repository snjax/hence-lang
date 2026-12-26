import Hence.Core.Exec.Verify
import Hence.Core.Exec.Shown
import Hence.Core.Sound.Proxied

/-! Certificates of contracts behind a proxy.

The paths of the other code are explored as if the account had it itself. What the bytes of the proxy do is a theorem, and
here its conditions are computed. The search finds the place of the address in the bytes, and the field in the layout. -/
namespace Hence.Core
open EVM (Bytes)

/-- What a verified contract behind a proxy proves. `init` creates the proxy. -/
structure VerifiedProxied (source : String) (B : Proxied) (init : Bytes) (need : Nat) (skip : List (List Nat)) : Prop where
  source : Spec.parse source = .ok B.code.spec
  guarantee : B.Guarantee init need
  reasons : B.code.Reasons skip

namespace Proxied

/-- The proxy `R` in front of this code. Nothing depends on this search. -/
def find (P : Package) (R : Bytes) : Proxied :=
  let B : Proxied := {code := P, proxy := R, front := (Sound.Front.find R).getD default}
  match P.places.find? fun (t,_) => {B with field := t}.holds with
  | some (t,_) => {B with field := t}
  | none => B

/-- Where the proxy has the address, for the reader. -/
def place (B : Proxied) : String := match B.front.site with
  | .code a => s!"0x{(BitVec.ofNat 160 a).toHex} in its code"
  | .slot k => s!"slot 0x{(BitVec.ofNat 256 k).toHex}"

/-- What is computed about the two codes, each with the kind of the fault and a text for the reader. -/
def conditions (B : Proxied) : List (String × String × Bool) := [
  ("unsupported","the proxy passes every call on to one address, which stands in its code or in a storage slot, and hands the answer back",
    B.front.checks B.proxy),
  ("layout",s!"a field of the specification has the address of the other code, {B.place}, and has this slot for itself",B.holds),
  ("unsupported","code behind a proxy calls nobody and does not look at its own code",B.code.solitary),
  ("unsupported","code behind a proxy has no lock",B.code.guard.isNone),
  ("unsupported","code behind a proxy has no fields that a constructor writes into it",B.code.holes.isEmpty)]

def passes (B : Proxied) : Bool := B.conditions.all (·.2.2)

theorem passes_sound {B : Proxied} (h : B.passes = true) (runtime : B.code.Runtime) : B.Checked := by
  simp only [passes,conditions,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true,Option.isNone_iff_eq_none] at h
  exact ⟨h.1,h.2.1,runtime,h.2.2.1,h.2.2.2.1,List.isEmpty_iff.mp h.2.2.2.2⟩

/-- The entries that a transaction cannot pay for, with their prices. -/
def dear (B : Proxied) : List (String × Nat × Nat) :=
  let P := B.code
  let T := B.front.toToll
  ((P.spec.methods.map fun (m : Spec.Method) => (m.canonical,Package.callPrice m,P.passed T m)) ++
    [("receive()",21000,P.passedBare T),("a call without a method",21000+16*4,P.passedIdle T)]).filter fun (_,a,b) => P.block < a + b

/-- The world after the creation, with the other code at the address that the proxy names. -/
def settled (B : Proxied) (j : World.Execution.State) : World.Execution.State :=
  let x := B.named Sample.place j
  {j with ledger := {j.ledger with code := fun a => if a = x then B.code.runtime else j.ledger.code a}}

end Proxied

namespace Verify
open Lean Meta Elab Command Term

deriving instance ToExpr for Sound.Fee
deriving instance ToExpr for Sound.Toll
deriving instance ToExpr for Sound.Site
deriving instance ToExpr for Sound.Front

/-- What is wrong with a contract behind a proxy before any path of its code is looked at. `core_proxied` needs that nothing is. -/
def _root_.Hence.Core.Proxied.faults (B : Proxied) : List Debt :=
  (B.conditions.filter (!·.2.2)).map (fun (reason,goal,_) => {reason, method := none, path := "proxy", pc := 0, goal}) ++
  (B.code.spec.methods.filter (!·.outputs.all Abi.Slot.taken)).map (fun m =>
    {reason := "unsupported", method := some m.canonical, path := "proxy", pc := 0, goal := "the types of the results bound the length of the answer"}) ++
  B.dear.map fun (m,price,gas) => {reason := "gas", method := some m, path := "proxy", pc := 0, goal := s!"{price} + {gas} ≤ {B.code.block}"}

/-- `core_proxied c for B from init within need` proves the guarantee of a contract behind a proxy. -/
elab "core_proxied " name:ident " for " rec_:ident " from " init:ident " within " need:num : command =>
  liftTermElabM <| unhurried do
    let root := (← getCurrNamespace) ++ name.getId
    let record ← realizeGlobalConstNoOverloadWithInfo rec_
    let B := Expr.const record []
    let init ← realizeGlobalConstNoOverloadWithInfo init
    let code ← evalAs Bytes (.const ``EVM.Bytes []) (.const init [])
    let need := need.getNat
    let base ← evalAs Proxied (.const ``Proxied []) B
    discard <| define (root ++ `package) (.const ``Package []) (← mkAppM ``Proxied.code #[B])
    let s ← Session.open_ root name (root ++ `package) []
    if s.calls then
      s.owe {reason := "unsupported", method := none, path := "", pc := 0, goal := "code behind a proxy calls nobody and has no loops"}
        m!"code with calls or loops cannot stand behind a proxy yet"
      s.settle
    let whole ← define (root ++ `whole) (.const ``Package []) (← mkAppM ``Proxied.whole #[B])
    unless decide (base.whole.Affordable code need) do
      s.owe {reason := "gas", method := none, path := "", pc := 0, goal := "the claims fit a transaction"}
        m!"a claimed gas bound does not fit the limit of {base.code.block}"
    let made ← Session.open_ (root ++ `creation) name (root ++ `whole) []
    try made.creation (root ++ `built) init code need catch e =>
      if hence.core.first.get (← getOptions) then throw e else logException e
    s.runtime (root ++ `runtime) false
    made.settle
    s.settle
    let of := fun n => global (root ++ n)
    prove (root ++ `affordable) (← mkAppM ``Package.Affordable #[whole,.const init [],mkNatLit need]) (← `(by native_decide))
    prove (root ++ `wire) (← mkEq (← mkAppM ``Abi.static #[s.spec]) (.const ``Bool.true [])) (← `(by native_decide))
    prove (root ++ `passes) (← mkEq (← mkAppM ``Proxied.passes #[B]) (.const ``Bool.true [])) (← `(by native_decide))
    prove (root ++ `prices) (← mkAppM ``Proxied.Affordable #[B]) (← `(by native_decide))
    s.computed (root ++ `stays) (← mkEq (← mkAppM ``Proxied.stays #[B]) (.const ``Bool.true [])) "no instruction of the code behind the proxy could remove or replace it"
    -- the constructor is the same for both codes
    discard <| define (root ++ `constructor) (.const ``Spec.Method []) (toExpr s.P.spec.creation)
    s.explain (root ++ `reasons)
    prove root (← mkAppM ``Proxied.Guarantee #[B,.const init [],mkNatLit need])
      (← `(Proxied.Certificate.guarantee ⟨Proxied.passes_sound $(of `passes) $(of `runtime),
        Package.Built.constructor $(of `built),$(of `affordable),$(of `wire),$(of `prices),$(of `stays)⟩))
    audit root

end Verify
end Hence.Core
