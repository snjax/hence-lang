import FormalEVM.IR.Auto.Batch.Allowance
import FormalEVM.IR.Auto.Batch.LedgerDomain
import FormalEVM.DSL.Source
import FormalEVM.DSL.Bounded
import FormalEVM.LP.Views
import FormalEVM.LP.Write

/-! Turn existing storage-level realizations into rows of a history catalog.
Local operations return one word. Approval writes require a
checked key domain. Each application connects its own dispatch, scope and DSL theorem
to an actual World receipt. The elaborator contributes no axioms. -/
namespace FormalEVM.IR.Auto.Batch.Leaf
open EVM DSL.Fixed Surface World.Execution

namespace Ledger
set_option maxRecDepth 16000
set_option maxHeartbeats 250000

private def atom? : DSL.Ty → Option Atom
  | .address => some .address
  | .bool => some .bool
  | .uint => some .uint
  | _ => none

private theorem typed (ts : List DSL.Ty) (ks : List Atom) (xs : List Nat)
    (shape : ts.mapM atom? = some ks)
    (clean : DSL.Fixed.accepts ks xs = true) :
    ts.length == xs.length && (ts.zip xs).all (fun (ty,n) => ty.fits n) := by
  induction ts generalizing ks xs with
  | nil =>
    simp at shape
    subst ks
    cases xs <;> simp_all [DSL.Fixed.accepts]
  | cons t ts ih =>
    cases ks <;> cases xs <;> simp only [DSL.Fixed.accepts,Bool.and_eq_true] at clean
    all_goals first | contradiction | skip
    all_goals
      simp [List.mapM_cons,Option.bind_eq_some_iff] at shape
    obtain ⟨ht,hk⟩ := shape
    have tail := ih _ _ hk clean.2
    cases t <;> simp [atom?] at ht <;> subst_vars <;> simp_all [Atom.accepts,DSL.Ty.fits]

theorem decoded {m : Token.Method} {i : Input}
    (zero : i.value = 0) (size : 4 + 32*(simple m).layout.length ≤ i.data.length)
    (tag : Region.sig i = methodID (simple m).canonical)
    (clean : (simple m).accepts (params (simple m) i) = true) : LP.Decodes m i := by
  have c : (simple m).canonical = (LP.method m).toSignature.canonical := by cases m <;> rfl
  have len : (simple m).layout.length = (LP.method m).inputs.length := by cases m <;> rfl
  have same : params (simple m) i = Token.arguments m i := by cases m <;> rfl
  rw [c] at tag
  rw [len] at size
  rw [same] at clean
  refine ⟨zero,size,tag,?_⟩
  exact typed _ _ _ (by cases m <;> rfl) clean

/-- The DSL's Nat representation alone cannot distinguish a fixed bytes32
result from uint256. Only publish matching external and internal headers. -/
class Published (α : Type) where
  lookup : α → String → Option Header

instance : Published DSL.Source.Program where
  lookup p name := do
    let m ← p.contract.method name
    guard (p.output m.toSignature == m.output.abi)
    header? m.toSignature

instance : Published DSL.Bounded.Program where
  lookup p name := do
    let m ← p.abi.functions.find? (fun x => x.name == name)
    header? m

def bind {α : Type} [Published α] (src : α) (p : Profile Unit) (m : Token.Method)
    (permit : Filter) (checked : p.Checked permit (simple m))
    (declared : (p.spec.method (simple m).name).bind (fun x => header? x.toSignature) =
      some (simple m))
    (_wire : Published.lookup src (simple m).name = some (simple m)) : Binding p permit :=
  ⟨simple m,checked,declared⟩

private def bindBytes32 (src : DSL.Source.Program) (p : Profile Unit) (m : Token.Method)
    (checked : p.Checked unrestricted (simple m))
    (declared : (ResultABI.bytes32 src).declared p.spec (request (simple m)))
    (codec : p.output = write 32) : Special p where
  entry := request (simple m)
  abi := .bytes32 src
  declared := declared
  checked := by
    intro j f native image i zero size tag clean live s pre
    obtain ⟨ans,adm,bill⟩ := checked j f rfl native image zero size tag clean live s pre
    exact ⟨ans,p.output,⟨codec,adm⟩,bill⟩

def pairs : LP.Scope := fun _ _ => True

-- Match the types of the existing implementation proof, not its binder names.
-- A shared fragment starts at a certified dispatch handoff. Standalone
-- implementations instead accept Decodes directly.
open Lean Elab Meta in
private def rows (ns dsl : Ident) (methods : Array Ident) (domain : Option Ident)
    (blocks : Option (Array Ident)) (expected : Option Expr) (byteWords := false) :
    Term.TermElabM Expr := do
  let proj (id : Ident) (n : Name) := mkIdentFrom id (id.getId ++ n)
  let src := proj dsl `program
  let valid := proj dsl `Valid
  let rep := proj ns `Represents
  let receipt := proj ns `External.receipt
  let eq := proj dsl `view_iff
  let accepts := proj dsl `View.Valid
  let args := proj dsl `View.args
  let validId ← resolveGlobalConstNoOverload valid
  let repId ← resolveGlobalConstNoOverload rep
  let live ← match domain with
    | none => `(pairs)
    | some d => `(Domain.live $d)
  let permit ← match domain with
    | none => `(unrestricted)
    | some d => `(Domain.permit $d)
  let mut rs : Array Term := #[]
  let mut seen := #[]
  for m in methods do
    let name := m.getId
    unless name.isAtomic do throwErrorAt m "expected one method name"
    if seen.contains name then throwErrorAt m "duplicate method {name}"
    seen := seen.push name
    let tag := mkIdentFrom m (``Token.Method ++ name)
    -- View constructors determine arity. For an action, use the DSL's
    -- equality for one or two addresses and a final amount.
    let getter := validId.getPrefix ++ `View ++ name
    let specified ← match (← getEnv).find? getter with
      | some ctor =>
        let method := mkIdentFrom m getter
        let mut v : Term := method
        let mut facts := #[]
        for i in [:ctor.type.getNumHeadForalls] do
          let offset := Syntax.mkNumLit (toString (4+32*i))
          v ← `($v (Token.arg i $offset))
          let bound ← match i with
            | 0 => `(ok.first (by simp))
            | 1 => `(ok.second (by simp))
            | _ => throwErrorAt m "unsupported getter arity"
          facts := facts.push bound
        `(($eq (v := $v) pre.1 f.sender.isLt
            (by simp [$accepts:ident,$args:ident, $[$facts:term],*])).mpr ⟨rfl,rfl⟩)
      | none =>
        let iff := proj dsl (.str .anonymous (name.getString! ++ "_iff"))
        let spec ← getConstInfo (← resolveGlobalConstNoOverload iff)
        let mut num := 0
        let mut sigType := spec.type
        while sigType.isForall do
          if sigType.bindingInfo!.isExplicit then num := num + 1
          sigType := sigType.bindingBody!
        match num with
        | 4 => `(($iff pre.1 f.sender.isLt (ok.first (by simp))
            (show Token.arg i 36 < 2^256 from EVM.read_lt 32 _)).mpr (Prod.eta _))
        | 5 => `(($iff pre.1 f.sender.isLt (ok.first (by simp)) (ok.second (by simp))
            (show Token.arg i 68 < 2^256 from EVM.read_lt 32 _)).mpr (Prod.eta _))
        | _ => throwErrorAt m "unsupported ledger transition arity"
    if name == `transferFrom then
      if let some mods := blocks then
        let some d := domain | throwErrorAt m "delegated transfers require a separated key scope"
        -- Derive the policy candidate from the DSL. Both the storage paths
        -- and the DSL transition must check against the same candidate.
        let issuer := proj dsl `minter
        let extended := (← getEnv).contains (validId.getPrefix ++ `minter)
        let fragment := proj ns (if extended then `fragment else `fragment.toShared)
        let entry := proj ns `beginCall
        let policy ← if extended then `(Allowance.Policy.issuerOrMax)
                      else `(Allowance.Policy.metered)
        let owner ← if extended then `($issuer:ident) else `(fun _ => 0)
        let ownerEq ← if extended then `(fun h _ => h.info.owner) else `(fun _ h => nomatch h)
        let lp ← if extended then `(fun h => h.lp) else `(fun h => h)
        let ledger ← if extended then `(fun h => h.ledger) else `(fun h => h)
        let same := proj ns `Represents.same
        let move := proj ns `Represents.move
        let approve := proj ns `Represents.approve
        let transfer := proj dsl `Valid.transfer
        let spend := proj dsl `Valid.spend
        let model ← `(({
                        policy := $policy, issuer := $owner, valid := $valid, repr := $rep,
                        lp := $lp, ledger := $ledger, owner := $ownerEq,
                        stable := fun _ _ _ _ => rfl,
                        same := fun h eq => $same h eq,
                        move := fun h x y => $move h x y,
                        approve := fun h sep pair => $approve h sep pair,
                        transfer := fun h b ok => $transfer h b ok,
                        spend := fun h b caller ok => $spend h b caller ok } : Allowance.Layout))
        let normalize ← if extended then `(tactic| skip)
                         else `(tactic| rw [Allowance.metered _ _ _ _ _ _ _ (by rfl)] at charged)
        rs := rs.push (← `(bind $src _ $tag $permit (by
          have tail : Allowance.Tail $fragment $policy := by verify_spend $fragment using [$mods,*]
          intro j f permitted native image i zero size tag clean _ s pre
          change $valid s ∧ $rep $live (project j f.owner) s at pre
          have ok := decoded (m := $tag) zero size tag clean
          have charged := Allowance.receipt $fragment $model tail native image
            (Allowance.start $fragment (($entry ok (context j f) (project j f.owner)).relax (by decide)))
            (ok.first (by simp)) (ok.second (by simp)) pre.1 pre.2
            (Domain.separate $d) (Domain.uses $d (m := $tag) (f := f) j permitted)
          $normalize:tactic
          refine ⟨_,?_,charged⟩
          exact $specified) (by rfl) (by rfl)))
        continue
    let impl := proj ns name
    let id ← resolveGlobalConstNoOverload impl
    let info ← getConstInfo id
    if domain.isNone && (info.type.find? (·.isConstOf ``LP.Separate)).isSome then
      throwErrorAt m "allowance updates require a separated key scope"
    let mut call : Term ← `($impl (e := context j f))
    let mut t := info.type
    while t.isForall do
      if t.bindingInfo!.isExplicit then
        let ty := t.bindingDomain!.getAppFn
        let arg ←
          if ty.isConstOf ``LP.Shared then
            let base := proj ns `fragment.toShared
            `($base:ident)
          else if ty.isConstOf ``LP.Fragment then
            let base := proj ns `fragment
            `($base:ident)
          else if ty.isConstOf ``IR.ReachedFrom then
            `(((LP.beginCall ok (context j f) (project j f.owner)).relax (by decide)))
          else if ty.isConstOf ``LP.Decodes then `(ok)
          else if ty.isConstOf validId then `(pre.1)
          else if ty.isConstOf repId then `(pre.2)
          else if ty.isConstOf ``LT.lt then `(f.sender.isLt)
          else if ty.isConstOf ``LP.Separate then
            let some d := domain | throwErrorAt m "missing separated key scope"
            `(Domain.separate $d)
          else if ty.isBVar then
            match domain with
            | none => `(trivial)
            | some d => `(Domain.uses $d (m := $tag) (f := f) j permitted)
          else
            throwErrorAt m "unhandled ledger premise {t.bindingName!} for {id}"
        call ← `($call $arg)
      t := t.bindingBody!
    let start ← if byteWords then `(bindBytes32 $src _ $tag)
                 else `(bind $src _ $tag $permit)
    let declaration ← if byteWords then `(by exact ⟨rfl,rfl⟩) else `(by rfl)
    rs := rs.push (← `($start (by
      intro j f permitted native image i zero size tag clean _ s pre
      change $valid s ∧ $rep $live (project j f.owner) s at pre
      have ok := decoded (m := $tag) zero size tag clean
      have impl := $call
      refine ⟨_,?_, $receipt native image impl⟩
      exact $specified) $declaration (by rfl)))
  Term.elabTerm (← `([$rs,*])) expected

/-- Supply the namespace of the compiled provider, its DSL and a list of
operations. The expected profile fixes the image, representation and cap. -/
elab "ledger_rows " ns:ident dsl:ident "[" ms:ident,* "]" : term <= expected =>
  rows ns dsl ms.getElems none none expected

elab "ledger_rows " ns:ident dsl:ident "[" ms:ident,* "]" " within " d:ident : term <= expected =>
  rows ns dsl ms.getElems (some d) none expected

/-- Regenerate delegated spending from verified basic blocks, including
issuers and unlimited approvals when the DSL authorizes those branches. -/
elab "ledger_rows " ns:ident dsl:ident "[" ms:ident,* "]" " within " d:ident
    " using " "[" mods:ident,* "]" : term <= expected =>
  rows ns dsl ms.getElems (some d) (some mods.getElems) expected

elab "bytes32_rows " ns:ident dsl:ident "[" ms:ident,* "]" : term <= expected =>
  rows ns dsl ms.getElems none none expected true

elab "bytes32_rows " ns:ident dsl:ident "[" ms:ident,* "]" " within " d:ident : term <= expected =>
  rows ns dsl ms.getElems (some d) none expected true

end Ledger
end FormalEVM.IR.Auto.Batch.Leaf
