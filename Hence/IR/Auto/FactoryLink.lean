import Hence.IR.Auto.FactoryPublication
import Hence.IR.Auto.FactoryAgreement

/-! Recover both owners' states from the same successful journal. The
    owner of a registry is the storage context, even under delegation. -/
namespace Hence.IR.Auto.FactoryLink
open World World.Execution FactoryEntry FactoryAgreement FactoryPublication CreateBoot
set_option maxRecDepth 12000

variable {p : Process} {asset : Address} {rt : Bytes}

theorem registry (separate : destination p ≠ p.env.owner) :
    book (successFor rt p asset) p.env =
      register (book p.journal p.env) asset (destination p) := by
  let addr := destination p
  let q := {p with journal := installed p rt}
  let t := Registry.Setup.configured (AbiCall.entry q addr)
    (AbiCall.child q addr (Registry.Setup.payload asset)) asset
  have same : book t p.env = book p.journal p.env := by
    change (if p.env.owner = addr then _ else
      (installed p rt).ledger.state.current p.env.owner) = _
    rw [ite_eq_right (Ne.symm separate)]
    change (if p.env.owner = addr then _ else
      ((attempted p).ledger.transfer p.env.owner addr 0).state.current p.env.owner) = _
    rw [ite_eq_right (Ne.symm separate)]
    rfl
  change (if p.env.owner = p.env.owner then register (book t p.env) asset addr else _) = _
  rw [ite_eq_left rfl,same]

/-- A published address comes with the full initial pool state, including
    supply, balances and allowances. The scope can be chosen after creation. -/
def initialized (j : State) (a creator asset : Address) (rt : Bytes) : Prop :=
  j.ledger.code a = rt ∧ j.ledger.nonce a = 1 ∧
  j.ledger.state.current a 0 = asset.val ∧ j.ledger.state.current a Exchange.factorySlot = creator.val ∧
  ∀ scope, Exchange.Represents scope (project j a)
    (DSL.Exchange.installed DSL.empty creator.val asset.val)

private theorem stored (p : Process) (a : Address) (s : State) (different : a ≠ p.env.owner)
    (code : s.ledger.code a = rt) (nonce : s.ledger.nonce a = 1)
    (zero : s.ledger.state.current a = fun _ => 0) :
    let q := {p with journal := s}
    let post := Registry.Setup.configured (AbiCall.entry q a)
      (AbiCall.child q a (Registry.Setup.payload asset)) asset
    initialized (publish {post with depth := p.journal.depth} p.env asset.val a.val)
      a p.env.owner asset rt := by
  intro q post
  refine ⟨code,nonce,?_⟩
  refine ⟨?_,?_,?_⟩
  case refine_1 | refine_2 =>
    simp only [publish,patch,context, q,ite_eq_right different,post,Registry.Setup.configured,
      AbiCall.child,ite_true,Exchange.configured,EVM.Storage.State.store_at,
      EVM.Storage.State.store_other _ _ (show 0 ≠ Exchange.factorySlot by decide)]
  intro scope
  let j := AbiCall.entry q a
  let f := AbiCall.child q a (Registry.Setup.payload asset)
  have blank : Exchange.Represents scope (project j a) DSL.empty :=
    (Exchange.Represents.empty scope).same zero
  refine (blank.install (context j f) asset.val).same ?_
  change (if a = p.env.owner then _ else post.ledger.state.current a) = _
  rw [ite_eq_right different]
  change (if a = a then _ else _) = _
  rw [ite_eq_left rfl]
  rfl

theorem configured (separate : destination p ≠ p.env.owner) :
    initialized (successFor rt p asset) (destination p) p.env.owner asset rt :=
  stored p (destination p) (installed p rt) separate
    (installed_image p rt).1 (installed_image p rt).2.1 (installed_image p rt).2.2

theorem before {code boot : Bytes} {make : Site} {j : State} {f : Frame} {key : Nat} :
    book (childSite code boot make j f key).journal f = book j f := by
  change (if f.owner = f.owner then book j f else book j f) = _
  rw [ite_eq_left rfl]


/-- A failed creation leaves the original journal intact. A returned address
    must name an installed, configured child and agree with the DSL on every
    registry key and the ABI result, using the actual setup observation.
    Retain the exact pending state so that later publications can preserve
    earlier participants without enumerating their storage. -/
def Matches (cfg : DSL.AtomicFactory.Config) (image : Bytes) (j : State) (f : Frame)
    (addr asset : Address) (post : State) (value : Option Outcome) : Prop :=
  ∃ o, value = some o ∧
    ((o.pending = j ∧ (o.exit = .exception ∨ o.exit = .reverted [])) ∨
     (∃ call, o.observed = [call] ∧ Initializes cfg f.owner addr asset call ∧
      o.exit = .returned (FactoryABI.reply addr.val) ∧
      o.pending = post ∧ book o.pending f = register (book j f) asset addr ∧
      initialized o.pending addr f.owner asset image ∧
      FactoryABI.transition cfg (book j f) f.data f.value (effects addr call) =
        some (book o.pending f, FactoryABI.reply addr.val)))

variable {cfg : DSL.AtomicFactory.Config} {j post : State} {f : Frame} {addr : Address}

theorem agrees {query : Observation} {value : Option Outcome}
    (h : Checked j [] query post addr value)
    (op : route cfg (Pure.input f) = some (.create asset.val))
    (free : book j f asset.val = 0)
    (init : query.exit = .returned [] → Initializes cfg f.owner addr asset query)
    (store : book post f = register (book j f) asset addr)
    (child : initialized post addr f.owner asset rt) :
    Matches cfg rt j f addr asset post value := by
  obtain ⟨o,r,_,bad|⟨hpost,out,nz,obs,done⟩⟩ := h
  · exact ⟨o,r,.inl bad⟩
  refine ⟨o,r,.inr ⟨query,obs,init done,out,hpost,?_,?_,?_⟩⟩
  · rw [hpost]; exact store
  · rw [hpost]; exact child
  · rw [hpost]; exact published op free nz (init done) store

def Refines (cfg : DSL.AtomicFactory.Config) (code boot rt : Bytes) (make : Site) : Prop :=
  ∀ (j : State) (f : Frame) (asset : Address), j.ledger.code f.codeAt = code →
    Calls.precompile f.codeAt = false → f.owner = f.codeAt →
    route cfg (Pure.input f) = some (.create asset.val) → book j f asset.val = 0 →
    let p := childSite code boot make j f asset.val
    (Ready p → Registry.Setup.Adapter.Environment p asset) →
    Matches cfg rt j f (destination p) asset (successFor rt p asset) (LocalCreate.run j f)


theorem setupFrame {code boot : Bytes} {price : Nat} {s : State}
    (done : (observeAt addr s price cfg code boot p asset).exit = .returned []) :
    Initializes cfg p.env.owner addr asset (observeAt addr s price cfg code boot p asset) :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,done⟩

theorem refines {code boot : Bytes} {make : Site}
    (run : FactoryRun.AllCreates cfg code boot Market.code make)
    (sig : FactoryRun.sig cfg = 0x66d38203) (existsCode : code ≠ []) :
    Refines cfg code boot Market.code make := by
  intro j f asset img ordinary owner op free p env
  rw [run j f asset.val img ordinary op free]
  by_cases low : f.gas < paid make boot j f asset.val
  · rw [ite_eq_left low]
    exact ⟨_,rfl,.inl ⟨rfl,.inl rfl⟩⟩
  rw [ite_eq_right low]
  by_cases ok : admissible p = true
  · have ready := CreateBoot.ready ok
    have separate : destination p ≠ p.env.owner := by
      intro eq
      have vac := ready.blank
      have same : destination p = f.codeAt := eq.trans owner
      rw [same] at vac
      exact existsCode (img.symm.trans vac)
    rw [ite_eq_left ok,Registry.Setup.Adapter.receipt sig ready (env ready)]
    have initial : book p.journal p.env = book j f :=
      before (code := code) (boot := boot) (make := make) (key := asset.val)
    have store : book (successFor Market.code p asset) f =
        register (book j f) asset (destination p) :=
      (registry (asset := asset) (rt := Market.code) separate).trans
        (congrArg (fun b => register b asset (destination p)) initial)
    exact agrees (closedReceipt cfg code boot j p asset) op free
      (setupFrame (addr := destination p) (s := installed p Market.code) (p := p)
        (price := need Market.code) (code := code) (boot := boot)) store
      (configured (p := p) (asset := asset) (rt := Market.code) separate)
  rw [ite_eq_right ok]
  obtain ⟨o,ho,_,_⟩ := FactoryPublication.refusal (addr := destination p) (post := j)
    (query := observeFor Market.code cfg code boot p asset) j p boot
  have h := CreateRefusal.rollback ho
  exact ⟨o,ho,.inl ⟨h.1,h.2.2⟩⟩

end Hence.IR.Auto.FactoryLink
