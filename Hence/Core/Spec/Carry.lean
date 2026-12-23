import Hence.Core.Spec.History
import Hence.Core.Spec.Prove
import Hence.Core.Certify

/-!
The last step to the deployed contract: a verified package and proved
properties of the same specification become one theorem.
-/
namespace Hence.Core
open EVM (Bytes Hash)
open World hiding Bytes
open World.Execution Storage Sound

/-- What a history of the bytecode `P` shows about the claims. The state is the one that the storage
    represents. It satisfies the claims right after the creation, before and after every
    transaction and at every call that a transaction to another contract makes. `Chain` says the
    same about each single change since the creation, with the changes during a call. -/
def Package.Shows (P : Package) (init : Bytes) (cs : List Spec.Claim) [H : Hash] (o : Order)
    (txs : List Transaction) : Prop :=
  o.Lawful → Spec.accepts P.spec.creation.inputs o.args = true → P.Ticks (blockTime o.world) → P.Timed txs →
    ∀ j, birth o (P.initcode init o) = some (.created j) → Lawful o.me txs j →
      ∃ asked r, ¬ Collides H P.layout.fieldBits asked ∧ P.At asked (account o.me j) (.idle r) ∧
        P.Endures (P.spec.Stands cs r) asked o.me txs r

/-- The properties `xs` hold for the package. `Verified.guarantee` tells when a history conforms:
    always, unless two hashed inputs collide, and it bounds how likely that is. -/
structure Carried (source text : String) (P : Package) (init : Bytes) (need : Nat) (skip : List (List Nat))
    (xs : List Spec.Property) : Prop where
  verified : Verified source P init need skip
  proved : Prove.Proved text xs
  same : ∀ x ∈ xs, x.spec = P.spec
  holds : ∀ x ∈ xs, ∀ [H : Hash] (o : Order) (txs : List Transaction), P.Conforms init need o txs →
    P.Shows init x.claims o txs

theorem carry {source text : String} {P : Package} {init : Bytes} {need : Nat} {skip : List (List Nat)}
    {xs : List Spec.Property} (verified : Verified source P init need skip) (proved : Prove.Proved text xs)
    (test : (P.spec.assumes.isEmpty && xs.all fun x => x.spec == P.spec) = true) :
    Carried source text P init need skip xs := by
  simp only [Bool.and_eq_true,List.isEmpty_iff,List.all_eq_true,beq_iff_eq] at test
  refine ⟨verified,proved,test.2,fun x m _ o txs conforms ok args ticks timed j made lawful => ?_⟩
  have fulfils := proved.holds x m
  rw [test.2 x m] at fulfils
  obtain ⟨asked,r,safe,_,at_,endures⟩ := fulfils.deployed test.1 conforms ok args ⟨ticks,timed⟩ made lawful
  exact ⟨asked,r.state,safe,at_,endures⟩

open Lean Meta Elab Command Term in
/-- `core_carried name : verified proved` states the properties for the bytecode. -/
elab "core_carried " name:ident " : " verified:ident proved:ident : command => do
  let full := (← getCurrNamespace) ++ name.getId
  liftTermElabM <| withDeclName full do
    let proof ← elabTerm (← `(carry $verified $proved (by native_decide))) none
    synthesizeSyntheticMVarsNoPostponing
    let proof ← instantiateMVars proof
    let type ← instantiateMVars (← inferType proof)
    if proof.hasMVar || type.hasMVar || proof.hasSorry then
      throwErrorAt name "the properties are not about this package"
    withOptions (Elab.async.set · false) do addDecl (.thmDecl {name := full, levelParams := [], type, value := proof})
    Verify.audit full
    logInfoAt name m!"hence-carried {full}"

end Hence.Core
