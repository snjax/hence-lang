import FormalEVM.IR.Auto.DynamicFrame
import FormalEVM.World.StaticRead
import FormalEVM.World.GatedStorage
import FormalEVM.World.WireCall

/-! Link a bounded tuple reader to an initial no-argument ABI query.
    The prefix cannot change persistent state. The child runs in the
    actual machine, including depth refusal and out-of-gas branches. -/
namespace FormalEVM.IR.Auto.Dynamic
open World World.Execution
attribute [local irreducible] EVM.read EVM.Storage.run

theorem width {bs : Bytes} {fs : List Field} {acc xs : List Nat}
    (h : stack bs fs acc = some xs) : xs.length = acc.length + 2 * fs.length := by
  induction fs generalizing acc with
  | nil => simp [stack] at h; simp [h]
  | cons a as ih =>
    rw [stack] at h
    cases eq : a.get bs with
    | none => simp [eq] at h
    | some b =>
      rw [eq] at h
      have v := ih (acc := b.size :: (4+b.start) :: acc) h
      simp at v ⊢
      omega

def query (name : String) (sig : DSL.Signature) : DSL.Interaction :=
  ⟨.scalar name,sig,[],.abi,.closed⟩

def payload (sig : DSL.Signature) : Bytes := EVM.write 4 (EVM.methodID sig.canonical)

structure Reads (a : DSL.Bounded.Action) (name : String) (sig : DSL.Signature) : Prop where
  head : a.method.body.head? = some ⟨[],.call (query name sig)⟩
  inputs : sig.inputs = []
  view : sig.mutability = .view

variable {a : DSL.Bounded.Action} {name : String} {sig : DSL.Signature}
  {f : Frame} {j : State} {target : Address}

theorem Reads.frame (h : Reads a name sig) (q : Process) (same : q.env.owner = f.owner)
    {ctx : DSL.Context} (src : ctx.read (.scalar name) = target.val) :
    Wire.frame Wire.ethereum (query name sig) ctx f (StaticRead.grant q target) =
      some (StaticRead.child q target (payload sig)) := by
  simp [Wire.frame,Wire.request,query,Wire.ethereum,DSL.Expr.eval,src,target.isLt,
    Wire.arguments,DSL.wireArgs,Frame.child,StaticRead.child,h.inputs,h.view,same,payload,Wire.pack]
  <;> rfl

def invoke (j : State) (q : Process) (t : Address) (args : Bytes) (xs : List Nat) :=
  if q.env.gas < StaticRead.fee q t then some ⟨j,.exception,0,q.observations⟩
  else if q.journal.depth+1 > 1024 then eval j (StaticRead.declined q t xs)
  else (run (StaticRead.entry q t) (StaticRead.child q t args)).bind
    (fun child => eval j (StaticRead.finish q t args xs child))

/-- Exact frame visible to a callee after the prefix. This fixes both the
    warm set from SLOAD and absence of any earlier child observations. -/
def prepared (j : State) (f : Frame) (key cost : Nat) : Process :=
  applyStorage (start j f) cost {} ((project j f.owner).touch key)

def QueryAt (j : State) (f : Frame) (name : String) (sig : DSL.Signature)
    (xs : List Nat) (target : Address) (key cost pc : Nat) : Prop :=
  ∃ q : Process, Gate.Linear (start j f) cost q ∧ q.journal.ledger = j.ledger ∧
    q.env = {f with gas := f.gas-cost} ∧ q.cpu.pc = pc ∧
    q.journal = (prepared j f key cost).journal ∧ q.observations = [] ∧
    StaticRead.Site q target (payload sig) xs ∧
    (∀ ctx : DSL.Context, ctx.read (.scalar name) = target.val →
      Wire.frame Wire.ethereum (query name sig) ctx f (StaticRead.grant q target) =
        some (StaticRead.child q target (payload sig))) ∧
    run j f = if f.gas < cost then some ⟨j,.exception,0,[]⟩
      else invoke j q target (payload sig) xs

def prefixCost (j : State) (f : Frame) (price fee key : Nat) :=
  price + fee + EVM.Storage.sloadCost ((project j f.owner).warm key)

structure Setup (code : Bytes) (sig : DSL.Signature) (width pc fee load key : Nat)
    (mem : Bytes) : Prop where
  prepare : ∀ (i : EVM.Input) (e : EVM.Storage.Env) (s : EVM.Storage.State) (xs : List Nat),
    xs.length = width →
    EVM.Storage.Plain code i e ⟨pc,xs,[]⟩ s fee ⟨load,key::0::4::0::32::xs,mem⟩ s
  fits : width ≤ 1018
  read : (code[load]?.getD 0).toNat = 0x54
  gas : (code[load+1]?.getD 0).toNat = 0x5a
  call : code[load+1+1]? = some 0xfa
  tag : mem.take 4 = payload sig
  space : 32 ≤ mem.length

theorem reach {code : Bytes} {pc price fee key load : Nat} {xs : List Nat} {mem : Bytes}
    (h : Reads a name sig) (native : World.Calls.precompile f.codeAt = false)
    (img : j.ledger.code f.codeAt = code) (asset : (project j f.owner).current key = target.val)
    (path : EVM.Storage.Plain code (Pure.input f) (context j f) {} (project j f.owner)
      price ⟨pc,xs,[]⟩ (project j f.owner))
    (setup : Setup code sig xs.length pc fee load key mem) :
    QueryAt j f name sig xs target key (prefixCost j f price fee key) (load+1) := by
  subst code
  have rd := Region.load (i := Pure.input f) (e := context j f) (s := project j f.owner)
    (k := key) (xs := 0::4::0::32::xs) (mem := mem) setup.read (by have := setup.fits; simp; omega)
  rw [asset] at rd
  have pre := EVM.Storage.join (EVM.Storage.join path (setup.prepare _ _ _ xs rfl)) rd
  let cost := prefixCost j f price fee key
  let q := applyStorage (start j f) cost ⟨load+1,target.val::0::4::0::32::xs,mem⟩
    ((project j f.owner).touch key)
  have lin : Gate.Linear (start j f) cost q := Gate.Linear.storage (p := start j f) pre
  have site : StaticRead.Site q target (payload sig) xs := by
    refine ⟨setup.gas,setup.call,?_,?_,setup.space,setup.fits⟩
    · simp only [payload,EVM.write_length]; rfl
    · simp only [payload,EVM.write_length,List.drop_zero]; exact setup.tag
  refine ⟨q,lin,?_,rfl,rfl,rfl,rfl,site,fun _ src => h.frame q rfl src,?_⟩
  · have eq := congrArg World.Calls.Journal.ledger (patch_project j f.owner)
    exact eq
  · rw [run,native]
    change eval j (start j f) = _
    split
    next low => exact lin.low low j
    next enough => exact (lin.paid (Nat.le_of_not_lt enough) j).trans (site.execute j)

/-- Keep the parser result for every frame, and expose the source query
    for every successful tuple and represented storage address. -/
def InstalledQuery (code : Bytes) (accepts : EVM.Input → Prop) (a : DSL.Bounded.Action)
    (name : String) (sig : DSL.Signature) (key price fee site : Nat) : Prop :=
  Reads a name sig ∧ ∀ (j : State) (f : Frame), World.Calls.precompile f.codeAt = false →
    j.ledger.code f.codeAt = code → accepts (Pure.input f) →
    ∀ (xs : List Nat), stack (f.data.drop 4) (fields a.params) [] = some xs →
    ∀ (target : Address), (project j f.owner).current key = target.val →
    QueryAt j f name sig xs target key (prefixCost j f price fee key) site

theorem linkQuery {code : Bytes} {accepts : EVM.Input → Prop} {pc price fee key load : Nat}
    {mem : Bytes} (h : Reads a name sig)
    (reader : ∀ i e s, accepts i → Checked code i e s pc price (fields a.params) [])
    (setup : Setup code sig (2 * (fields a.params).length) pc fee load key mem) :
    InstalledQuery code accepts a name sig key price fee (load+1) := by
  refine ⟨h,?_⟩
  intro j f native img accept xs decoded target addr
  have path := reader (Pure.input f) (context j f) (project j f.owner) accept
  change Outcome _ _ _ _ _ _ (stack (f.data.drop 4) (fields a.params) []) at path
  rw [decoded] at path
  have size : xs.length = 2 * (fields a.params).length := by simpa using width decoded
  rw [← size] at setup
  exact reach h native img addr path setup

end FormalEVM.IR.Auto.Dynamic
