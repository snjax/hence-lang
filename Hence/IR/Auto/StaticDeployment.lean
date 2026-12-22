import Hence.IR.Auto.BoundedMigration
import Hence.IR.Auto.Relation.MigrationDeploy

/-! A bounded relay may have the first implementation's static constructor.
    Only its runtime is replaced. All three images, argument lists, senders,
    access lists and budgets are checked independently. -/
namespace Hence.IR.Auto
open World World.Execution Proof Proof.Account
namespace Migration
open EVM hiding Bytes

inductive Constructor where
  | closed (xs : Genesis)
  | single (m : DSL.Method) (key bits : Nat)
  | batch (m : DSL.Method) (bs : Batch.Schedule)

/-- Bind the constructor to the parsed source and the exact image. Runtime
    behavior is certified separately by BoundedMigration for all three sites. -/
inductive Origin (raw : List Nat) (a : DSL.Contract) (l : Layout) (init rt : Bytes) :
    Bool → Constructor → Prop where
  | closed {xs c r} : Verified raw a l xs c r → Boot xs l init rt →
      Origin raw a l init rt false (.closed xs)
  | single {m k bits} {R : Prop} : Parameterized raw a m l k bits init rt R →
      Origin raw a l init rt true (.single m k bits)
  | batch {m bs} {R : Prop} : Constructed raw a m l bs init rt R →
      Origin raw a l init rt true (.batch m bs)

def Constructor.enough (c : Constructor) (l : Layout) (init rt : Bytes) (x : Proxy.Setup)
    (target : Address) (args : List Nat) : Prop :=
  let base := Deployment.base (init ++ Batch.encode args) + Deployment.accessFee x.access
  let s := Deployment.initial target.val x.access
  match c with
  | .closed xs => args = [] ∧ Budget xs l init rt x
  | .single _ k bits => ∃ n, args = [n] ∧ n < 2^bits ∧
      base + Parameter.spent (26 + Parameter.loadFee rt.length + Parameter.guardFee bits) k n s +
        Deployment.deposit rt ≤ x.gas
  | .batch m bs => m.toSignature.accepts args = true ∧
      Batch.Pairwise.clean bs.distinct x.sender.val args = true ∧
      base + Batch.cost rt m.inputs bs args x.sender.val s + Deployment.deposit rt ≤ x.gas

def Constructor.initializes (c : Constructor) (a : DSL.Contract) (sender : Address)
    (args : List Nat) (s : DSL.State) : Prop :=
  match c with
  | .closed _ => a.initializes sender.val [] {result := .success 0} s
  | .single m .. | .batch m _ =>
    DSL.Source.Factory.initializes ⟨⟨a,[]⟩,m⟩ sender.val args [] {result := .success 0} s

variable {raw a l init rt flag c}

theorem Origin.progress (v : Origin raw a l init rt flag c) {x target args}
    (ok : c.enough l init rt x target args) :
    ∃ s, Creates (init ++ Batch.encode args) rt x target s ∧ Ready a l s ∧
      c.initializes a x.sender args (state l s) := by
  cases v with
  | @closed xs old code verified boot =>
    obtain ⟨rfl,budget⟩ := ok
    let y := {x with gas := Genesis.cap xs (slot l) old code + Deployment.accessFee x.access}
    obtain ⟨_,ran⟩ := Boot.installs (target := target) (x := y) verified.creation (Nat.le_refl _)
    simp only [Batch.encode,List.flatMap_nil,List.append_nil]
    exact ⟨_,boot.installs budget,(verified.fresh x.sender.isLt ran).2,
      (verified.initializes _ _ _ x.sender.isLt).1⟩
  | single v =>
    obtain ⟨n,rfl,bound,gas⟩ := ok
    simp only [Batch.encode,List.flatMap_cons,List.flatMap_nil,List.append_nil] at gas ⊢
    have ran := v.progress x.sender.val target.val n x.access bound x.gas gas
    exact ⟨_,⟨_,ran⟩,(v.fresh x.sender.isLt ran).2,(v.initializes _ _ _ _ x.sender.isLt bound).1⟩
  | batch v =>
    obtain ⟨valid,passed,gas⟩ := ok
    have ran := v.progress _ target.val args _ x.sender.isLt valid passed _ gas
    exact ⟨_,⟨_,ran⟩,(v.fresh x.sender.isLt ran).2,(v.initializes _ _ _ _ x.sender.isLt valid passed).1⟩

end Migration
open Migration

def StaticDeployment (route : Relation.Route) (deploy code : Bytes)
    (admin first second : Address) (cap : Nat) (l l' : Layout) (p : Plan) (abi behavior u v : Bool)
    (raw : List Nat) (init rt : Bytes) (raw' : List Nat) (init' rt' : Bytes) :=
  BoundedMigration code admin first second cap l l' p abi behavior u v raw init rt raw' init' rt' ∧
  ∃ a b c e, Origin raw a l init rt u c ∧ Origin raw' b l' init' rt' v e ∧
    Origin raw a l deploy code u c ∧
    Relation.Launch ⟨admin,first,second,true⟩ route fun target ledger x y z =>
      ∀ xs ys zs, c.enough l init rt x first xs → e.enough l' init' rt' y second ys →
      c.enough l deploy code z target zs →
      ∃ s t j, Account.launch (init ++ Batch.encode xs) ledger x.sender first x.gas x.access = some s ∧
        Account.launch (init' ++ Batch.encode ys) s.ledger y.sender second y.gas y.access = some t ∧
        Account.launch (deploy ++ Batch.encode zs) t.ledger z.sender target z.gas z.access = some j ∧
        j.ledger.code first = rt ∧ j.ledger.code second = rt' ∧ j.ledger.code target = code ∧
        c.initializes a z.sender zs (state l (project j target)) ∧
        Typed a l false (project j target) ∧
        ∀ f : Frame, f.owner = target → f.codeAt = target → WorldReady a l code j f

theorem StaticDeployment.certify {route deploy code admin first second cap l l' p abi behavior
    u v raw init rt raw' init' rt' a b c e}
    (proxy : BoundedMigration code admin first second cap l l' p abi behavior u v
      raw init rt raw' init' rt')
    (old : Origin raw a l init rt u c) (later : Origin raw' b l' init' rt' v e)
    (boot : Origin raw a l deploy code u c)
    (stable : Durable l) (isolated : Isolated a l)
    (seq : Relation.Consecutive ⟨admin,first,second,true⟩ route) :
    StaticDeployment route deploy code admin first second cap l l' p abi behavior u v
      raw init rt raw' init' rt' := by
  refine ⟨proxy,a,b,c,e,old,later,boot,seq.launch ?_⟩
  intro target ledger place x y z xs ys zs gx gy gz
  obtain ⟨_,hx,_⟩ := old.progress gx
  obtain ⟨_,hy,_⟩ := later.progress gy
  obtain ⟨_,hz,ready,started⟩ := boot.progress gz
  obtain ⟨s,t,j,f1,f2,f3,firstCode,secondCode,image,current,original⟩ := triple place hx hy hz
  have fresh := ready.reset stable current.symm
  refine ⟨s,t,j,f1,f2,f3,firstCode,secondCode,image,?_,(initial isolated).mpr fresh,?_⟩
  · rw [stable.same current]; exact started
  · intro f owner dest
    refine ⟨dest ▸ place.native,dest ▸ image,?_,owner ▸ fresh.1⟩
    rw [owner,original,←current]
    exact fresh.1.1

end Hence.IR.Auto
