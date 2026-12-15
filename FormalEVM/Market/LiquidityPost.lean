import FormalEVM.Market.Replay
import FormalEVM.IR.Auto.ServiceSeedResult

/-! Join the LP guard, actual external observation and payment proof at
    the next persistent state. All prices are evaluated at this frame. -/
namespace FormalEVM.Market.Replay
open World World.Execution IR IR.Auto DSL.Exchange.Full
open ServiceLiquidityEntry (Method Branch)
open ServiceLPResult (Issued Redeemed Committed)
open DSL.LP (mint burn supply)

set_option maxRecDepth 16000
set_option maxHeartbeats 600000
attribute [local irreducible] run project EVM.read

variable {actions : List Nat} {boot body : EVM.Bytes} {base total : Nat} {w : Witness}
  {j : State} {f : World.Frame} {o : Outcome} {live : LP.Scope} {s : DSL.State}

/-- Keep the actual entry tests, including the fused ABI/deadline check,
    available for consumers of the settlement receipt. -/
def AdmittedLP (actions : List Nat) (w : Witness) (j : State) (f : Frame)
    (branch : Branch) : Prop :=
  let d := snapshot (start j f)
  let m : Method := match branch with | .remove => .burn | _ => .issue
  let l := w.lpLayout
  liquidityGuards w = true ∧ ∃ prog, DSL.Service.Translation actions imports prog ∧
    ServiceLiquidityEntry.linked actions imports l w.issueName w.burnName = true ∧
    ∃ g ∈ w.gates, g.matchesSource prog w.targets (m.endpoint w.issueName w.burnName) = true ∧
      g.before = m.before l ∧ g.accepts d = true ∧ branch.admits l d (project j f.owner)

/-- The witness for a quote is tied to an actual static call, the observed
    prefix, and the successful payment and event receipt at that prefix. -/
def Resize (actions : List Nat) (w : Witness) (live : LP.Scope)
    (j : State) (f : World.Frame) (s : DSL.State) (o : Outcome) (t : DSL.State)
    (branch : Branch) : Prop :=
  o.pending.ledger.state.transient f.owner 0 = 0 ∧
  f.readOnly = false ∧ AdmittedLP actions w j f branch ∧
  ∃ (p b : Process) (token : Address),
    p.env = {f with gas := p.env.gas} ∧ snapshot p = snapshot (start j f) ∧
    p.observations = [] ∧ DSL.Exchange.token s = token.val ∧
    b.env = {f with gas := b.env.gas} ∧ snapshot b = snapshot (start j f) ∧
    match branch with
    | .seed =>
      supply s = 0 ∧ t = mint s f.sender.val (j.ledger.balance f.owner) ∧
      ∃ factory : Address, DSL.Exchange.factory s = factory.val ∧
        image p = j.ledger.code f.codeAt ∧ ServiceSeedResult.Registry p w.seedSite factory token b ∧
        Issued actions imports b o s (ServiceSeed.amount (Pure.input p.env))
          (snapshot p).balance (Committed live t)
    | .add =>
      ∃ n x y, ServiceReserveHistory.Read p token b.observations n ∧
        ServiceReserveHistory.Locked f.owner token [] b.observations n ∧
        ServiceMoreIssue.quote (snapshot p) (supply s) n = some (x,y) ∧
        (w.adds.all (·.holds (Pure.input p.env) x y) = true ∧ supply s + y < EVM.modulus) ∧
        t = mint s f.sender.val y ∧ Issued actions imports b o s x y (Committed live t)
    | .remove =>
      ∃ n x y, ServiceReserveHistory.Read p token b.observations n ∧
        ServiceReserveHistory.Locked f.owner token [] b.observations n ∧
        ServiceRedemption.quote (snapshot p) (supply s) n = some (x,y) ∧
        (w.removes.all (·.holds (Pure.input p.env) x y) = true ∧
          Token.arg (Pure.input p.env) 4 ≤ DSL.LP.balance s p.env.sender.val) ∧
        t = burn s f.sender.val (EVM.read 32 (f.data.drop 4)) ∧
        Redeemed actions imports b o s x y (Committed live t)

private theorem cleanMint (h : DSL.Ambient.Clean s) (who amount : Nat) :
    DSL.Ambient.Clean (mint s who amount) :=
  ⟨h.address,h.balance,h.timestamp,h.payment⟩

private theorem cleanBurn (h : DSL.Ambient.Clean s) (who amount : Nat) :
    DSL.Ambient.Clean (burn s who amount) :=
  ⟨h.address,h.balance,h.timestamp,h.payment⟩

theorem Checked.resize {prog : DSL.Service.Program} (h : Checked actions boot body base total w)
    (src : DSL.Service.Translation actions imports prog) (m : Method)
    (img : j.ledger.code f.codeAt = body) (owner : f.codeAt = f.owner)
    (native : Calls.precompile f.codeAt = false)
    (hit : Region.sig (Pure.input f) = ServiceRoute.tag (m.endpoint w.issueName w.burnName))
    (rep : Exchange.Represents live (project j f.owner) s) (valid : DSL.Exchange.Valid s)
    (clean : DSL.Ambient.Clean s) (eth : j.ledger.balance f.owner < EVM.modulus)
    (payment : f.value ≤ j.ledger.balance f.owner) (ran : run j f = some o)
    (ok : o.exit.success = true) :
    ∃ t, Resize actions w live j f s o t (m.branch (project j f.owner)) ∧
      DSL.Ambient.Clean t ∧ Committed live t (project o.pending f.owner) := by
  obtain ⟨_,_,_,_,_,_,p,ready,settled⟩ :=
    h.liquidityRun.success src m img owner native hit rep valid eth payment ran ok
  have rwMode := ready.rw
  rw [ready.frame] at rwMode
  have admission : AdmittedLP actions w j f (m.branch (project j f.owner)) := by
    -- The history can supply any linked layout. Resolve the stored one
    -- directly, so the guard projection uses the very same witness.
    obtain ⟨g,mem,matched,before,path⟩ :=
      (h.lpPaths.resolve h.views.decoding h.lpSource src m).2 j f img native hit
    have method : (match m.branch (project j f.owner) with
        | .remove => Method.burn | _ => Method.issue) = m := by
      by_cases zero : (project j f.owner).current 1 = 0 <;> cases m <;> simp [Method.branch,zero]
    unfold AdmittedLP
    dsimp only
    rw [method]
    refine ⟨h.lpGuards,prog,src,h.lpSource,g,mem,matched,before,?_⟩
    apply Classical.byContradiction
    intro denied
    obtain ⟨_,eq⟩ := ServiceLiquidityEntry.Resolved.refused path denied
    rw [eq] at ran
    prune_failures ran with ok
  generalize m.branch (project j f.owner) = kind at admission ready settled ⊢
  let token : Address := ⟨DSL.Exchange.token s,valid.metadata.token⟩
  have labels : p.env.owner = f.owner ∧ p.env.sender = f.sender ∧ p.env.data = f.data := by
    rw [ready.frame]; exact ⟨rfl,rfl,rfl⟩
  have frame {b : Process} (eq : b.env = {p.env with gas := b.env.gas}) :
      b.env = {f with gas := b.env.gas} := by rw [eq,ready.frame]
  cases kind with
  | seed =>
    let factory : Address := ⟨DSL.Exchange.factory s,valid.metadata.factory⟩
    have zero : supply s = 0 := rep.lp.total.symm.trans ready.tests.1
    have atOwner : p.env.codeAt = p.env.owner := by rw [ready.frame]; exact owner
    obtain ⟨b,reg,paid⟩ := ServiceSeedResult.success (seed := w.seedSite) (target := factory)
      (token := token) h.lpResult ready.img atOwner (ready.represented rep) valid zero
      (by rw [ready.snap]; exact eth) rfl (Eq.symm settled) ok
    have addr := reg.owner.trans labels.1
    have free := paid.2.2.1
    have post := paid.2.2.2.1
    rw [addr] at free post
    refine ⟨_,⟨free,rwMode,admission,p,b,token,ready.frame,ready.snap,ready.observed,rfl,
      frame reg.frame,reg.snap.trans ready.snap,zero,?_,factory,rfl,ready.img.trans img.symm,reg,paid⟩,cleanMint clean _ _,post⟩
    rw [labels.2.1,ready.snap]
    rfl
  | add =>
    obtain ⟨b,n,ans,read,locked,_,x,y,quote,guards,paid⟩ := settled
    rw [labels.1,ready.observed] at locked
    have addr : b.env.owner = f.owner := by rw [ans.frame]; exact labels.1
    have sender : b.env.sender = f.sender := by rw [ans.frame]; exact labels.2.1
    have free := paid.2.2.1
    have post := paid.2.2.2.1
    rw [addr] at free post
    exact ⟨_,⟨free,rwMode,admission,p,b,token,ready.frame,ready.snap,ready.observed,rfl,
      frame ans.frame,ans.snap.trans ready.snap,n,x,y,read,locked,quote,guards,by rw [sender],paid⟩,cleanMint clean _ _,post⟩
  | remove =>
    obtain ⟨b,n,ans,read,locked,_,x,y,quote,guards,paid⟩ := settled
    rw [labels.1,ready.observed] at locked
    have addr : b.env.owner = f.owner := by rw [ans.frame]; exact labels.1
    have sender : b.env.sender = f.sender := by rw [ans.frame]; exact labels.2.1
    have data : b.env.data = f.data := by rw [ans.frame]; exact labels.2.2
    have free := paid.2.2.1
    have post := paid.2.2.2.1
    rw [addr] at free post
    exact ⟨_,⟨free,rwMode,admission,p,b,token,ready.frame,ready.snap,ready.observed,rfl,
      frame ans.frame,ans.snap.trans ready.snap,n,x,y,read,locked,quote,guards,by rw [sender,data],paid⟩,cleanBurn clean _ _,post⟩

end FormalEVM.Market.Replay
