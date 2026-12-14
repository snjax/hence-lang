import FormalEVM.Proof.ViewRouter.Package
import FormalEVM.Proof.ViewRouter.Peer

/-! One closed request binds literal source, creation and runtime for both
parties. Linking accepts any ordered subset of a scalar peer's pure/views.
No dependency on the optimizer, peer manifest or reported ABI. -/
namespace FormalEVM.Proof.ViewRouter
open World World.Execution DSL.ViewRouter DSL.StaticForward
open StaticForward (ctx remote selector Requested body widths Refines wireSize)
open IR.Auto (Good Layout Genesis Verified)
set_option maxHeartbeats 700000
set_option maxRecDepth 10000

def matchesPeer (d : DSL.Contract) (s : Spec) : Bool :=
  s.mode == .certified && d.name == s.target &&
  match d.method s.method with
  | none => false
  | some m => m.name == s.method && m.inputs == s.signature.inputs &&
    m.output == .uint && m.mutability != .nonpayable

/-- These conditions describe the actual world at the time of a call.
    Installation, storage invariants and transaction-original word bounds
    are residual hypotheses. No assumption on a peer's answer is used. -/
structure Ready (d : DSL.Contract) (l : Layout) (c : Bytes) (j : State) (a : Address) : Prop where
  installed : j.ledger.code a = c
  state : Good d l (project j a)
  original : ∀ k, k < EVM.modulus → j.ledger.state.original a k < EVM.modulus

structure Linked (raw : List Nat) (a : Address) (init rt : Bytes) (base total : Nat)
    (src : List Nat) (boot server : Bytes) (d : DSL.Contract) (l : Layout) (xs : Genesis) : Prop where
  client : Delivery raw a init rt base total true
  peer : Verified src d l xs boot server
  ordinary : Calls.precompile a = false
  subset : (description raw).rows.all (matchesPeer d) = true

/-- The call proof needs the runtime part of a peer certificate. The enclosing
delivery still binds the source and the full deployment evidence. -/
structure Link (raw : List Nat) (a : Address) (init rt : Bytes) (base total : Nat)
    (d : DSL.Contract) (l : Layout) (server : Bytes) : Prop where
  client : Delivery raw a init rt base total true
  runtime : IR.Auto.Runtime d l server
  ordinary : Calls.precompile a = false
  subset : (description raw).rows.all (matchesPeer d) = true

variable {d : DSL.Contract} {s : Spec} {m : DSL.Method} {a : Address} {j : State} {f : Frame}

private theorem indices (n off : Nat) (i : EVM.Input) :
    Surface.words i n off =
      (List.range n).map fun k => EVM.read 32 (i.data.drop (off + 32*k)) := by
  induction n generalizing off with
  | zero => rfl
  | succ n ih =>
    rw [Surface.words,List.range_succ_eq_map,List.map_cons,List.map_map,ih (off+32)]
    simp only [Nat.mul_zero,Nat.add_zero,Function.comp_def]
    simp only [show ∀ k : Nat, off + 32*k.succ = off+32+32*k by intro; omega]

private theorem childArgs (ins : m.inputs = s.signature.inputs) :
    IR.StaticABI.args m (Pure.input (remote s.arity a j f).child) = (ctx s f).args := by
  simp only [IR.StaticABI.args,ctx,Surface.args,ins,Spec.signature,List.length_replicate,indices]
  apply List.map_congr_left
  intro k h
  have hk := List.mem_range.mp h
  change EVM.read 32 ((f.data.take (4+32*s.arity)).drop (4+32*k)) = EVM.read 32 (f.data.drop _)
  rw [List.drop_take,LibraryClient.readTake (by omega)]

private theorem childDecodes (name : m.name = s.method) (ins : m.inputs = s.signature.inputs)
    (small : s.arity ≤ 7) (sent : Requested s.arity (selector s) a j f) :
    IR.StaticABI.Decodes m (Pure.input (remote s.arity a j f).child) := by
  have long : (widths s.arity).wire.toNat ≤ f.data.length := sent.1.1.2
  rw [wireSize small] at long
  refine ⟨?_,⟨rfl,?_⟩,?_⟩
  · have canon : m.toSignature.canonical = s.signature.canonical := by
      simp only [DSL.Signature.canonical,name,ins,Spec.signature]
    rw [canon]
    change EVM.read 4 (f.data.take (4+32*s.arity)) = selector s
    rw [LibraryClient.readTake (by omega)]
    exact sent.1.2
  · change 4+32*m.inputs.length ≤ (f.data.take (4+32*s.arity)).length
    simp [ins,Spec.signature,long]
  · rw [childArgs ins]
    unfold DSL.Signature.accepts
    rw [ins]
    exact DSL.StaticForward.accepts (s := s) (StaticForward.args s _)

variable {raw src : List Nat} {init rt boot server : Bytes} {base total : Nat}
  {l : Layout} {xs : Genesis}

structure Resolution (s : Spec) (a : Address) (j : State) (f actual : Frame)
    (d : DSL.Contract) (l : Layout) (server : Bytes) : Prop where
  abi : Refines s a j f actual
  child : Requested s.arity (selector s) a j f →
    let t := remote s.arity a j f
    ∃ m, d.method s.method = some m ∧ m.name = s.method ∧
      IR.StaticABI.Decodes m (Pure.input t.child) ∧
      IR.StaticABI.args m (Pure.input t.child) = (ctx s f).args ∧
      Peer.Resolved d l server m t.entry t.child
  total : ∃ out, run j actual = some out
  success : ∀ out data, run j actual = some out → out.exit = .returned data →
    let t := remote s.arity a j f
    ∃ n, n < 2^256 ∧ data = EVM.write 32 n ∧
      Peer.Reply d l s.method t.entry t.child (ctx s f).args n

/-- For an eligible call the actual STATICCALL leads to a peer DSL execution
with the same arguments and the router as caller. All gas budgets are covered.
Requests that fail before entry do not require a fictional child invocation. -/
theorem Link.resolve (cert : Link raw a init rt base total d l server)
    (native : Calls.precompile f.codeAt = false) (loaded : j.ledger.code f.codeAt = rt)
    (hit : Eligible (description raw) f s) (ready : Ready d l server j a) :
    Resolution s a j (charged (description raw) f) f d l server := by
  let q := charged (description raw) f
  let t := remote s.arity a j q
  have h := cert.client.calls j f s native loaded hit
  have member : s ∈ (description raw).rows := List.mem_of_find?_eq_some hit.1
  have valid := List.all_eq_true.mp cert.client.selected s member
  simp only [declaredFor,Bool.and_eq_true,decide_eq_true_eq] at valid
  have small := valid.1.1.1.2
  have sub := List.all_eq_true.mp cert.subset s member
  unfold matchesPeer at sub
  cases found : d.method s.method with
  | none => simp [found] at sub
  | some m =>
    simp [found] at sub
    obtain ⟨_,⟨⟨name,ins⟩,word⟩,_⟩ := sub
    have args : IR.StaticABI.args m (Pure.input t.child) = (ctx s q).args := childArgs ins
    have entered (sent : Requested s.arity (selector s) a j q) :
        Peer.Resolved d l server m t.entry t.child :=
      Peer.resolve cert.runtime cert.ordinary ready.installed
        ⟨f.owner.isLt,a.isLt,ready.original⟩ ready.state
        (by rw [name]; exact found) word (childDecodes name ins small sent)
    refine ⟨h,fun sent => ⟨m,found,name,childDecodes name ins small sent,args,entered sent⟩,?_,?_⟩
    · cases eq : run j f with
      | some => exact ⟨_,rfl⟩
      | none =>
        have ⟨sent,missing⟩ := h.unsupported.mp eq
        obtain ⟨b,ran,_⟩ := (entered sent).child
        change run t.entry t.child = none at missing
        rw [ran] at missing
        contradiction
    · intro out data ran returned
      obtain ⟨sent,b,n,bRun,decoded,fit,bytes⟩ := h.returned ran returned
      obtain ⟨b',ran',_,reply⟩ := (entered sent).child
      have eq : b' = b := Option.some.inj (ran'.symm.trans bRun)
      subst b'
      have model := reply n decoded
      rw [name,args] at model
      exact ⟨n,fit,bytes,model⟩

/-- Only the eligible branch needs installation and storage premises for the peer. -/
def Resolves (raw : List Nat) (a : Address) (rt : Bytes)
    (d : DSL.Contract) (l : Layout) (server : Bytes) : Prop :=
  ∀ (j : State) (f : Frame), Calls.precompile f.codeAt = false → j.ledger.code f.codeAt = rt →
    (¬Surface.Single ((description raw).contract a.val) (Pure.input f) ∧ Surface.Refused j f) ∨
    ∃ s, Eligible (description raw) f s ∧
      (Ready d l server j a → Resolution s a j (charged (description raw) f) f d l server)

theorem Link.execute (cert : Link raw a init rt base total d l server) :
    Resolves raw a rt d l server := by
  intro j f native installed
  by_cases ok : Surface.Single ((description raw).contract a.val) (Pure.input f)
  · obtain ⟨s,hit⟩ := (cert.client.dispatch _).mp ok
    exact Or.inr ⟨s,hit,cert.resolve native installed hit⟩
  · exact Or.inl ⟨ok,cert.client.closed j f native installed ok⟩

theorem Linked.link (cert : Linked raw a init rt base total src boot server d l xs) :
    Link raw a init rt base total d l server :=
  ⟨cert.client,cert.peer.runtime,cert.ordinary,cert.subset⟩

theorem Linked.resolve (cert : Linked raw a init rt base total src boot server d l xs)
    (native : Calls.precompile f.codeAt = false) (loaded : j.ledger.code f.codeAt = rt)
    (hit : Eligible (description raw) f s) (ready : Ready d l server j a) :
    Resolution s a j (charged (description raw) f) f d l server :=
  cert.link.resolve native loaded hit ready

def Paired (raw : List Nat) (a : Address) (init rt : Bytes) (base total : Nat)
    (src : List Nat) (boot server : Bytes) : Prop :=
  ∃ d l xs, Linked raw a init rt base total src boot server d l xs ∧ Resolves raw a rt d l server

theorem Linked.paired (cert : Linked raw a init rt base total src boot server d l xs) :
    Paired raw a init rt base total src boot server :=
  ⟨d,l,xs,cert,cert.link.execute⟩

end FormalEVM.Proof.ViewRouter
