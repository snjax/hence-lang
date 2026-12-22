import Hence.Proof.ViewRouter.Linked
import Hence.IR.Auto.BoundedDeploy
/-! Link an existing read-only router to both epochs of the CREATE proxy.
    The client sees the proxy as the storage owner. A successful result
    must satisfy the original method on the active physical layout. -/

namespace Hence.IR.Auto.Migration
open World World.Execution Proof.Account
open DSL.ViewRouter DSL.StaticForward Proof.ViewRouter
open Proof.StaticForward (selector ctx remote Requested)
open Proof.OracleClient (decode)

structure Reader where
  source : List Nat
  init : Bytes
  code : Bytes
  base : Nat
  total : Nat

/-- Only the subscribed methods must preserve their declarations. Every
    new admissible state must also satisfy the original peer invariants.
    The client names the original peer. Its replacement at the same proxy
    can have a different name, but must retain each selected DSL method. -/
def supports (a b : DSL.Contract) (g : Group) :=
  a.valid && Retention.includes a.addresses b.addresses && Retention.includes a.invariants b.invariants &&
    g.rows.all fun s => matchesPeer a s &&
      decide (a.method s.method = b.method s.method) && decide (selector s ≠ Proxy.selector)

variable {a b : DSL.Contract} {l : Layout} {s : Spec} {g : Group} {n : Nat} {args : List Nat}
    {f : Frame} {j : State} {target : Address}

private theorem preserves (ok : supports a b g = true) (mem : s ∈ g.rows)
    (reply : Peer.Reply b l s.method j f args n) : Peer.Reply a l s.method j f args n := by
  simp only [supports,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨valid,addresses⟩,invariants⟩,selected⟩ := ok
  obtain ⟨⟨_,same⟩,_⟩ := selected s mem
  have prev : ∀ u, b.invariant u → a.invariant u :=
    fun _ h => ⟨fun x hx => h.1 x (Retention.included addresses x hx),
      fun i hi => h.2 i (Retention.included invariants i hi)⟩
  obtain ⟨trace,t,admit,good,unchanged⟩ := reply
  refine ⟨trace,t,?_,⟨good.1,prev _ good.2⟩,unchanged⟩
  have post : ∀ p : DSL.Plan, p.realizes a (state l (project j f.owner)) (state l t) ↔
      p.realizes b (state l (project j f.owner)) (state l t) := by
    intro p
    unfold DSL.Plan.realizes
    split <;> simp only [good.2,prev _ good.2]
  refine ⟨valid,admit.2.1,prev _ admit.2.2.1,?_⟩
  have admitted := admit.2.2.2
  simp only [same,post] at admitted ⊢
  exact admitted

namespace Relay
abbrev Serves (d : Relay) := BoundedABI.Serves d d.table false d.runtime
abbrev Protocol (d : Relay) := BoundedMigration.Protocol d d.table d.runtime
abbrev Installed (d : Relay) := InstalledAt d d.runtime

/-- Use the model frame for routing, preserving the original EVM run
    and the argument correspondence established by the ABI certificate. -/
theorem route {d : Relay} {v : Bool} {rt : Bytes} (serves : d.Serves v a l rt)
    (ready : WorldReady a l d.runtime j f) (typed : Typed a l v (project j f.owner))
    (impl : j.ledger.code (if v then d.second else d.first) = rt)
    (miss : EVM.read 4 f.data ≠ Proxy.selector) :
    let g := d.model f
    let k := (Proxy.ticket d j g).entry
    let child := Proxy.child d j g
    ∃ r, ProxyJournal.route d j g = some r ∧ run j f = some (r.result d j g) ∧
      Typed a l v (project (r.result d j g).pending f.owner) ∧
      WorldReady a l rt k child ∧ (project k f.owner).current = (project j f.owner).current ∧
      state l (project k f.owner) = state l (project j f.owner) ∧
      BoundedABI.Matches a f child ∧ EVM.read 4 g.data ≠ Proxy.selector := by
  obtain ⟨o,play,ran,post,settled,_⟩ := serves j f ready typed impl miss
  change BoundedABI.Relayed d d.table a l rt j f o at settled
  obtain ⟨r,path,rfl,ok,current,reads,args,_⟩ := settled
  refine ⟨r,path,ran,post,ok,current,reads,args,?_⟩
  intro hit
  change EVM.read 4 (BoundedRelay.model d.table f).data = _ at hit
  simp [BoundedRelay.play,BoundedRelay.relay,hit] at play
end Relay

variable {d : Relay}
set_option maxHeartbeats 180000
set_option maxRecDepth 5000
attribute [local irreducible] run eval drive

private theorem noReply (entry : State) (left : Nat) (seen : List Observation)
    (data : Bytes) (n : Nat) :
    decode (Proxy.denied entry left seen data).exit ≠ .returned n := by
  unfold Proxy.denied
  split <;> intro bad <;> contradiction

private theorem delegated {d : Proxy.Config} {r : ProxyJournal.Route} {n : Nat}
    (hit : EVM.read 4 f.data ≠ Proxy.selector)
    (route : ProxyJournal.route d j f = some r)
    (ok : decode (r.result d j f).exit = .returned n) :
    ∃ o, r = .delegated o ∧ decode o.exit = .returned n := by
  cases r with
  | admin =>
    unfold ProxyJournal.route at route
    rw [ite_eq_right hit] at route
    split at route
    · simp at route
    split at route
    · simp at route
    cases step : run (Proxy.ticket d j f).entry (Proxy.child d j f) <;>
      simp [step] at route
  | short => contradiction
  | deep => exact (noReply _ _ _ _ _ ok).elim
  | delegated a =>
    refine ⟨a,rfl,?_⟩
    simp only [ProxyJournal.Route.result,ProxyJournal.relay] at ok
    split at ok
    next success =>
      unfold Proxy.accepted at ok
      split at ok
      · contradiction
      · change decode (.returned (Calls.data a.exit)) = _ at ok
        cases h : a.exit <;> rw [h] at success ok <;> first | contradiction | exact ok
    next => exact (noReply _ _ _ _ _ ok).elim

variable {rt : Bytes} {v : Bool} {r : Reader} {m : DSL.Method}

structure Live (d : Relay) (a : DSL.Contract) (l : Layout) (rt : Bytes)
    (v : Bool) (j : State) (target : Address) : Prop where
  proxy : j.ledger.code target = d.runtime
  impl : j.ledger.code (if v then d.second else d.first) = rt
  typed : Typed a l v (project j target)
  original : ∀ k, k < EVM.modulus → j.ledger.state.original target k < EVM.modulus

private theorem pass {j' : State} {f' : Frame} {o : Outcome}
    (runtime : Runtime a l rt) (ready : WorldReady a l rt j' f')
    (entered : run j' f' = some o)
    (owner : f'.owner = f.owner) (caller : f'.sender = f.sender)
    (static : f'.readOnly = f.readOnly) (matched : BoundedABI.Matches a f f')
    (current : (project j' f.owner).current = (project j f.owner).current)
    (reads : state l (project j' f.owner) = state l (project j f.owner))
    (found : a.method m.name = some m) (word : m.output = .uint)
    (dec : StaticABI.Decodes m (Pure.input f))
    (reply : decode o.exit = .returned n) :
    Peer.Reply a l m.name j f (StaticABI.args m (Pure.input f)) n := by
  have args := matched m (List.mem_of_find?_eq_some found)
  have child := Peer.resolve (j := j') (f := f') runtime ready.ordinary ready.installed
    ⟨f'.sender.isLt,f'.owner.isLt,ready.original⟩ ready.good found word (args.1.mpr dec)
  obtain ⟨x,ran,_,returns⟩ := child.child
  have eq := Option.some.inj (ran.symm.trans entered)
  subst x
  have h := returns _ reply
  unfold Peer.Reply at h
  rw [args.2 dec,owner,caller,static,reads,current] at h
  exact h

section
-- Keep the gas calculation and journal interpreter opaque while
-- composing the independently certified frame and ABI rules.
attribute [local irreducible] Proxy.child Proxy.ticket ProxyJournal.route ProxyJournal.Route.result project state
private theorem relay (serves : Relay.Serves d v a l rt) (runtime : Runtime a l rt)
    (live : Live d a l rt v j f.owner) (native : Calls.precompile f.codeAt = false)
    (owner : f.codeAt = f.owner) (miss : EVM.read 4 f.data ≠ Proxy.selector)
    (found : a.method m.name = some m) (word : m.output = .uint)
    (dec : StaticABI.Decodes m (Pure.input f)) :
    ∃ o, run j f = some o ∧ ∀ n, decode o.exit = .returned n →
      Peer.Reply a l m.name j f (StaticABI.args m (Pure.input f)) n := by
  let g := d.model f
  obtain ⟨r,route,ran,_,ready,current,reads,args,hit⟩ :=
    Relay.route (d := d) (j := j) (f := f) serves ⟨native,(congrArg j.ledger.code owner).trans live.proxy,live.original,live.typed.1⟩ live.typed live.impl miss
  refine ⟨_,ran,?_⟩
  intro n ok
  obtain ⟨x,rfl,resp⟩ := delegated (d := d) (j := j) (f := g) hit route ok
  have entered : run (Proxy.ticket d j g).entry (Proxy.child d j g) = some x :=
    (ProxyJournal.entered route).2.1
  refine pass (a := a) (l := l) (m := m) (n := n) (o := x) (rt := rt)
    (j := j) (f := f) (j' := (Proxy.ticket d j g).entry) (f' := Proxy.child d j g)
    runtime ready entered ?_ ?_ ?_ args current reads found word dec resp
  all_goals unfold Proxy.child; rfl

end

/-- Delivery.closed handles malformed calls. For every eligible frame,
    including gas and depth refusal, exact ABI forwarding is unconditional.
    The installed proxy and the active storage type suffice to prove
    totality and to interpret every success against both specifications. -/
def Reads (r : Reader) (target : Address) (d : Relay) (v : Bool)
    (active original : DSL.Contract) (l : Layout) (rt : Bytes) :=
  ∀ (j : State) (f : Frame) (s : Spec), Calls.precompile f.codeAt = false →
    j.ledger.code f.codeAt = r.code → Eligible (description r.source) f s →
    let q := charged (description r.source) f
    Proof.StaticForward.Refines s target j q f ∧ (Live d active l rt v j target →
      (∃ o, run j f = some o) ∧
      ∀ o data, run j f = some o → o.exit = .returned data →
        let t := remote s.arity target j q
        ∃ n, n < 2^256 ∧ data = EVM.write 32 n ∧
          Peer.Reply active l s.method t.entry t.child (ctx s q).args n ∧
          Peer.Reply original l s.method t.entry t.child (ctx s q).args n)

set_option maxHeartbeats 450000

private theorem reads (client : Delivery r.source target r.init r.code r.base r.total true)
    (ordinary : Calls.precompile target = false)
    (serves : Relay.Serves d v b l rt) (runtime : Runtime b l rt)
    (ok : ∀ s ∈ (description r.source).rows, matchesPeer a s = true ∧ selector s ≠ Proxy.selector ∧
      a.method s.method = b.method s.method)
    (old : ∀ s ∈ (description r.source).rows, ∀ {j f args n},
      Peer.Reply b l s.method j f args n → Peer.Reply a l s.method j f args n) :
    Reads r target d v b a l rt := by
  intro j f s native loaded hit
  let q := charged (description r.source) f
  let t := remote s.arity target j q
  have h := client.calls j f s native loaded hit
  refine ⟨h,?_⟩
  intro live
  have member : s ∈ (description r.source).rows := List.mem_of_find?_eq_some hit.1
  have valid := List.all_eq_true.mp client.selected s member
  simp only [declaredFor,Bool.and_eq_true,decide_eq_true_eq] at valid
  have small := valid.1.1.1.2
  obtain ⟨sub,miss,same⟩ := ok s member
  unfold matchesPeer at sub
  rw [same] at sub
  cases found : b.method s.method with
  | none => simp [found] at sub
  | some m =>
    simp [found] at sub
    obtain ⟨_,⟨⟨name,ins⟩,word⟩,_⟩ := sub
    have args : StaticABI.args m (Pure.input t.child) = (ctx s q).args := childArgs ins
    have entered (sent : Requested s.arity (selector s) target j q) :
        ∃ o, run t.entry t.child = some o ∧ ∀ n, decode o.exit = .returned n →
          Peer.Reply b l m.name t.entry t.child (StaticABI.args m (Pure.input t.child)) n := by
      have dec : StaticABI.Decodes m (Pure.input t.child) := childDecodes name ins small sent
      have sel : EVM.read 4 t.child.data = selector s := by
        have canon : m.toSignature.canonical = s.signature.canonical := by
          simp only [DSL.Signature.canonical,name,ins,Spec.signature]
        exact dec.1.trans (congrArg EVM.methodID canon)
      exact relay (m := m) (j := t.entry) (f := t.child) serves runtime
        ⟨live.proxy,live.impl,live.typed,live.original⟩ ordinary rfl
        (sel.symm ▸ miss) (by rw [name]; exact found) word dec
    constructor
    · cases eq : run j f with
      | some => exact ⟨_,rfl⟩
      | none =>
        obtain ⟨sent,missing⟩ := h.unsupported.mp eq
        obtain ⟨o,ran,_⟩ := entered sent
        change run t.entry t.child = none at missing
        rw [ran] at missing
        contradiction
    · intro out data ran returned
      obtain ⟨sent,o,n,exec,decoded,fit,bytes⟩ := h.returned ran returned
      obtain ⟨o',exec',reply⟩ := entered sent
      have eq : o' = o := Option.some.inj (exec'.symm.trans exec)
      subst o'
      have model := reply n decoded
      rw [name,args] at model
      exact ⟨n,fit,bytes,model,old s member model⟩


structure Reader.Checked (r : Reader) (target : Address) (a b : DSL.Contract) : Prop where
  client : Delivery r.source target r.init r.code r.base r.total true
  stable : supports a b (description r.source) = true

variable {rt' : Bytes} {l' : Layout} {cap : Nat}

theorem Reader.Checked.execute (client : Reader.Checked r target a b) (ordinary : Calls.precompile target = false)
    (service : Relay.Protocol d cap a l rt b l' rt') (first : Runtime a l rt) (second : Runtime b l' rt') :
    Reads r target d false a a l rt ∧ Reads r target d true b a l' rt' := by
  have ok := client.stable
  simp only [supports,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at ok
  have sel := ok.2
  exact ⟨reads client.client ordinary service.before first
          (fun s h => ⟨(sel s h).1.1,(sel s h).2,rfl⟩) (fun _ _ {_ _ _ _} x => x),
         reads client.client ordinary service.after second
          (fun s h => ⟨(sel s h).1.1,(sel s h).2,(sel s h).1.2⟩) (fun _ h {_ _ _ _} x => preserves client.stable h x)⟩

end Hence.IR.Auto.Migration
namespace Hence.IR.Auto
open World World.Execution Proof Proof.Account Migration

def ReaderLinks (readers : List Reader) (target : Address) (code : Bytes)
    (admin firstAddr secondAddr : Address) (cap : Nat) (l l' : Layout) (u v : Bool)
    (raw : List Nat) (init rt : Bytes) (raw' : List Nat) (init' rt' : Bytes) : Prop :=
  ∃ (d : Relay) (a b : DSL.Contract),
    d.runtime = code ∧ d.toConfig = ⟨admin,firstAddr,secondAddr,true⟩ ∧
    Version raw a l init rt u ∧ Version raw' b l' init' rt' v ∧
    Relay.Protocol d cap a l rt b l' rt' ∧
    ∀ r ∈ readers, Reader.Checked r target a b ∧
      Reads r target d false a a l rt ∧ Reads r target d true b a l' rt'

theorem BoundedMigration.withReaders {sender nonce target code admin firstAddr secondAddr cap
    l l' p abi behavior u v raw init rt raw' init' rt' a b readers}
    (cert : BoundedMigration code admin firstAddr secondAddr cap l l' p abi behavior u v
      raw init rt raw' init' rt')
    (seq : EVM.Create.Sequence sender nonce firstAddr secondAddr target)
    (old : Version raw a l init rt u) (new : Version raw' b l' init' rt' v)
    (clients : ∀ r ∈ readers, Reader.Checked r target a b) :
    ReaderLinks readers target code admin firstAddr secondAddr cap l l' u v raw init rt raw' init' rt' := by
  obtain ⟨t,left,right,v₁,v₂,protocol⟩ := cert.protocol
  let d : Relay := ⟨⟨admin,firstAddr,secondAddr,true⟩,t,code⟩
  have same : left = a :=
    congrArg DSL.Source.Program.contract (Option.some.inj (v₁.program.symm.trans old.program))
  have same' : right = b :=
    congrArg DSL.Source.Program.contract (Option.some.inj (v₂.program.symm.trans new.program))
  subst left right
  refine ⟨d,a,b,rfl,rfl,old,new,protocol,?_⟩
  intro r member
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,above⟩ := seq
  exact ⟨clients _ member,(clients _ member).execute
    (by simp [Calls.precompile,Nat.not_le_of_lt above]) protocol old.runtime new.runtime⟩

def ProxyReaders (readers : List Reader) (sender : Address) (nonce : Nat) (target : Address)
    (deploy code : Bytes) (admin firstAddr secondAddr : Address) (cap : Nat)
    (l l' : Layout) (p : Plan) (abi behavior : Bool)
    (raw : List Nat) (init rt : Bytes) (raw' : List Nat) (init' rt' : Bytes) : Prop :=
  BoundedSequence sender nonce target deploy code admin firstAddr secondAddr cap l l' p abi behavior
    raw init rt raw' init' rt' ∧
  ReaderLinks readers target code admin firstAddr secondAddr cap l l' false false raw init rt raw' init' rt'

theorem BoundedSequence.withReaders {sender nonce target deploy code admin firstAddr secondAddr cap
    l l' p abi behavior raw init rt raw' init' rt' a b readers}
    (cert : BoundedSequence sender nonce target deploy code admin firstAddr secondAddr cap l l' p abi behavior
      raw init rt raw' init' rt')
    (old : Version raw a l init rt false) (new : Version raw' b l' init' rt' false)
    (clients : ∀ r ∈ readers, Reader.Checked r target a b) :
    ProxyReaders readers sender nonce target deploy code admin firstAddr secondAddr cap l l' p abi behavior
      raw init rt raw' init' rt' :=
  ⟨cert,cert.1.1.withReaders cert.2.1 old new clients⟩

end Hence.IR.Auto
