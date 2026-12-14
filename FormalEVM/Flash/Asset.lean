import FormalEVM.Flash.Hook
import FormalEVM.Token.ExternalBool
import FormalEVM.V1.Packet

namespace FormalEVM.Flash.Loan
open World World.Execution World.Calls
open DSL.Examples.Token (bal supply Reachable)
set_option maxRecDepth 12000
set_option maxHeartbeats 600000

structure Asset (k : Token.Scope) (s : DSL.State) (j : State) : Prop where
  installed : j.ledger.code 30 = Token.code
  valid : Reachable s
  rep : Token.Represents k (project j 30) s
  tracked : k (.balance 256)

variable {c : Outbound} {k : Token.Scope} {s : DSL.State} {p : Process}
  {r : Outcome} {j : State} {a : Address} {n due : Nat}

theorem Asset.bound (h : Asset k s j) : s (bal 256) ≤ supply :=
  (DSL.Examples.Token.invariant_iff.mp h.valid.valid.1).bound _

theorem Asset.move (h : Asset k s j) {l : State}
    (code : l.ledger.code = j.ledger.code)
    (same : l.ledger.state.current 30 = j.ledger.state.current 30) : Asset k s l := by
  refine ⟨by rw [code]; exact h.installed,h.valid,?_,h.tracked⟩
  intro cell mem
  exact (congrFun same cell.slot).trans (h.rep cell mem)

def Checked (c : Outbound) (k : Token.Scope) (s : DSL.State) (p : Process) (r : Outcome) :=
  Token.External.Summary k s (c.ticket p).entry (c.child p) r ∧
  c.Accepted r.exit ∧ Path (c.atCall p) (c.after p r)

theorem execute (installed : image p = code) (asset : Asset k s p.journal)
    (target : c.target = 30)
    (covers : ∀ m, Token.Decodes m (Pure.input (c.child p)) →
      Token.Covers k (Pure.input (c.child p)) (context p.journal (c.child p)) m) :
    V1.Abort (c.atCall p) ∨ ∃ r, Checked c k s p r := by
  rcases c.startCall p installed with stop|entered
  · exact .inl stop
  have ready : Token.External.Ready k s (c.ticket p).entry (c.child p) := by
    rw [c.entry]
    have own : (c.child p).owner = 30 := target
    have tag : (c.child p).codeAt = 30 := target
    refine ⟨by rw [tag]; decide,?_,asset.valid,?_,covers⟩
    · rw [tag]; exact asset.installed
    · rw [own]; exact asset.rep
  obtain ⟨a,run,info⟩ := ready.exec
  have same : a.pending.ledger.code = p.journal.ledger.code := by
    rw [info.isolated,c.entry]; rfl
  rcases c.executed p a installed entered run info.metered (fun _ => by
      rw [same]; exact installed) with stop|⟨ok,path⟩
  · exact .inl stop
  exact .inr ⟨a,info,ok,path⟩

theorem Checked.installed (result : Checked c k s p r) :
    (c.after p r).journal.ledger.code = p.journal.ledger.code := by
  rw [c.journal p r result.2.1,result.1.isolated,c.entry]; rfl

theorem Checked.transient (result : Checked c k s p r) :
    (c.after p r).journal.ledger.state.transient = p.journal.ledger.state.transient := by
  rw [c.journal p r result.2.1,result.1.isolated,c.entry]; rfl

theorem Checked.outside (result : Checked c k s p r) {other : Address} (diff : other ≠ c.target) :
    (c.after p r).journal.ledger.state.current other = p.journal.ledger.state.current other := by
  rw [c.journal p r result.2.1,result.1.isolated,c.entry]
  simp [patch,Outbound.child,Journal.touch,diff]

def account : EVM.Input :=
  ⟨EVM.write 4 0x70a08231 ++ EVM.write 32 256,0⟩

theorem balanceQuery : Token.Decodes .balanceOf account := by
  refine ⟨⟨rfl,by decide +kernel,?_⟩,by decide +kernel⟩
  rw [←(Token.binding _).1]; rfl

structure Read (c : Outbound) (k : Token.Scope) (s : DSL.State)
    (p : Process) (r : Outcome) : Prop where
  checked : Checked c k s p r
  amount : Outbound.value r = s (bal 256)
  current : (c.after p r).journal.ledger.state.current = p.journal.ledger.state.current
  logs : (c.after p r).journal.ledger.state.logs = p.journal.ledger.state.logs
  asset : Asset k s (c.after p r).journal

theorem Checked.read (asset : Asset k s p.journal)
    (target : c.target = 30) (args : Pure.input (c.child p) = account)
    {a : Outcome} (result : Checked c k s p a) :
    Read c k s p a := by
  have decode : Token.Decodes .balanceOf (Pure.input (c.child p)) := args.symm ▸ balanceQuery
  have key : Token.arg (Pure.input (c.child p)) 4 = 256 := by rw [args]; rfl
  let frame := c.child p
  have owner : frame.owner = 30 := target
  have codeAt : frame.codeAt = 30 := target
  have dataEq := result.1.physical
  rw [c.entry,localRun] at dataEq
  change observe _ frame.owner (EVM.Storage.run (p.journal.ledger.code frame.codeAt)
    (Pure.input frame) (context p.journal frame) frame.gas (project p.journal frame.owner)) = _ at dataEq
  have rep := asset.rep _ asset.tracked
  have proof := Token.balanceOfCertified decode (context p.journal frame)
    (project p.journal 30) s asset.valid frame.sender.isLt (by rw [key]; exact rep)
  rw [owner,codeAt,asset.installed,proof.2,key,Token.readResult] at dataEq
  have ok := result.2.1
  split at dataEq
  · cases dataEq; exact Bool.noConfusion ok.1
  have fit : s (bal 256) < 256^32 := Nat.lt_of_le_of_lt asset.bound (by decide)
  have post := c.journal p a ok
  have current : (c.after p a).journal.ledger.state.current = p.journal.ledger.state.current := by
    rw [post]; cases dataEq
    funext other
    by_cases h : other = 30 <;> simp [patch,Journal.touch,project,EVM.Storage.State.touch,h]
  refine ⟨result,?_,current,?_,asset.move result.installed (congrFun current 30)⟩
  · cases dataEq
    change EVM.read 32 (EVM.write 32 (s (bal 256))) = _
    rw [EVM.read_write,Nat.mod_eq_of_lt fit]
  · rw [post]; cases dataEq; rfl

theorem query (installed : image p = code) (asset : Asset k s p.journal)
    (target : c.target = 30) (args : Pure.input (c.child p) = account) :
    V1.Abort (c.atCall p) ∨ ∃ r, Read c k s p r := by
  have decode : Token.Decodes .balanceOf (Pure.input (c.child p)) := args.symm ▸ balanceQuery
  have key : Token.arg (Pure.input (c.child p)) 4 = 256 := by rw [args]; rfl
  rcases execute installed asset target (by
    intro m ok
    rw [Token.unambiguous ok decode,Token.Covers,key]
    exact asset.tracked) with stop|⟨a,result⟩
  · exact .inl stop
  exact .inr ⟨a,result.read asset target args⟩

structure Sent (k : Token.Scope) (s : DSL.State) (p : Process) (a : Address) (n due : Nat)
    (r : Outcome) (t : DSL.State) (events : List DSL.Effect) : Prop where
  checked : Checked (send a n due) k s p r
  nonzero : a.val ≠ 0
  dsl : DSL.Examples.Token.admits "transfer"
    (DSL.Examples.Token.sendContext s 256 a.val n false) [] ⟨.success 1,events⟩ t
  asset : Asset k t ((send a n due).after p r).journal
  logs : Token.Trace (context p.journal ((send a n due).child p)) (project p.journal 30)
    events ((send a n due).after p r).journal.ledger.state.logs

theorem Checked.sent (asset : Asset k s p.journal)
    (pool : p.env.owner.val = 256) (rw : p.env.readOnly = false)
    (fits : n < EVM.modulus)
    (info : Checked (send a n due) k s p r) :
    ∃ t events, Sent k s p a n due r t events := by
  let packet : V1.Packet := ⟨false,a,256,n,0⟩
  let c := send a n due
  have wire : Pure.input (c.child p) = packet.input := rfl
  have decode : Token.Decodes .transfer (Pure.input (c.child p)) := by
    rw [wire]; exact packet.decodes fits
  have args : Token.arguments .transfer (Pure.input (c.child p)) = [a.val,n] := by
    rw [wire]; exact packet.amount_args fits
  have ready := info.1.boolean (by rw [c.entry]; exact asset.installed)
    decode rfl info.2.1.1
  obtain ⟨events,t,unique,valid,rep,logs⟩ := ready.transition
  have spec := (unique ⟨.success 1,events⟩ t).mpr ⟨rfl,rfl⟩
  have sender : (context (c.ticket p).entry (c.child p)).caller = 256 := pool
  have static : (context (c.ticket p).entry (c.child p)).static = false := rw
  rw [Token.Admits,args,sender,static] at spec
  change DSL.Examples.Token.admits "transfer"
    (DSL.Examples.Token.sendContext s 256 a.val n false) [] ⟨.success 1,events⟩ t at spec
  have post := c.journal p r info.2.1
  refine ⟨t,events,info,?_,spec,⟨?_,valid,?_,asset.tracked⟩,?_⟩
  · intro hz
    have ok := ((DSL.Examples.Token.transfer_iff asset.valid.valid.1 (by decide)
        a.isLt fits).mp spec).1
    simp [DSL.Examples.Token.sendPlan,hz] at ok
  · rw [info.installed]; exact asset.installed
  · rw [post]; exact rep
  · rw [post]
    rw [c.entry] at logs
    exact logs

theorem disburse (installed : image p = code) (asset : Asset k s p.journal)
    (pool : p.env.owner.val = 256) (rw : p.env.readOnly = false)
    (fits : n < EVM.modulus) (layout : Token.Move.Layout k 256 a.val) :
    V1.Abort ((send a n due).atCall p) ∨ ∃ r t events, Sent k s p a n due r t events := by
  let packet : V1.Packet := ⟨false,a,256,n,0⟩
  let c := send a n due
  have wire : Pure.input (c.child p) = packet.input := rfl
  have decode : Token.Decodes .transfer (Pure.input (c.child p)) := by
    rw [wire]; exact packet.decodes fits
  have args : Token.arguments .transfer (Pure.input (c.child p)) = [a.val,n] := by
    rw [wire]; exact packet.amount_args fits
  have key : Token.arg (Pure.input (c.child p)) 4 = a.val := (List.cons.inj args).1
  have caller : (context p.journal (c.child p)).caller = 256 := pool
  rcases execute (c := c) installed asset rfl (by
    intro m ok
    rw [Token.unambiguous ok decode,Token.Covers,key,caller]
    exact layout) with stop|⟨r,info⟩
  · exact .inl stop
  exact .inr ⟨r,info.sent asset pool rw fits⟩

end FormalEVM.Flash.Loan
