import Hence.Market.Layout
import Hence.Market.Route.Run
import Hence.Market.Liquidity.Locked
import Hence.Market.PeerReady
import Hence.Market.RoutePaths

namespace Hence.Market.Route
open World World.Execution
open DSL.Exchange.Full.Liquidity (Trace)
open Liquidity (Origin Live Model)
open Peer (Mode word)
set_option maxRecDepth 24000
set_option maxHeartbeats 800000

variable {o : Origin} {p : Process} {a : Outcome}
  {peer recipient : Address} {eth n : Nat} {tr : Trace}
  {mode : Mode} {args : Bytes} {rest : List Nat}

/-- A peer receives ETH, so balance preservation is not the frame condition.
    Persistent pool records and the transient lock do survive the call. -/
theorem paid (h : Live o p o.source)
    (ran : run (PeerCall.entry p peer eth) (PeerCall.child p peer eth args) = some a)
    (rest : List Nat) :
    Live o (PeerCall.finish p peer eth args rest a) o.source := by
  let j := PeerCall.entry p peer eth
  have past : j.ledger.code = p.journal.ledger.code ∧ j.ledger.state = p.journal.ledger.state := by
    simp only [j,Send.entry,Calls.Ledger.transfer]
    split <;> exact ⟨rfl,rfl⟩
  have gate : Gate.Installed (j.ledger.code p.env.owner) reject := by rw [past.1]; exact h.gate
  have busy : Gate.locked j p.env.owner := by rw [Gate.locked,past.2]; exact h.busy
  have cover := Gate.covered (j:=j) gate busy (fun e => e) ran
  refine ⟨(PeerCall.image_eq ran rest).trans h.img,h.same,h.direct,h.rw,?_,h.rep.same ?_,h.valid⟩
  · change Gate.locked (PeerCall.finish p peer eth args rest a).journal p.env.owner
    cases ok : a.exit.success
    · rw [PeerCall.rollback ok]; exact h.busy
    rw [PeerCall.committed ok]
    change a.pending.ledger.state.transient p.env.owner 0 ≠ 0
    rw [cover.intact.transient]
    exact busy
  · change (PeerCall.finish p peer eth args rest a).journal.ledger.state.current p.env.owner =
      p.journal.ledger.state.current p.env.owner
    cases ok : a.exit.success
    · rw [PeerCall.rollback ok]; rfl
    rw [PeerCall.committed ok]
    change a.pending.ledger.state.current p.env.owner = _
    rw [cover.intact.persistent,past.2]

def sold : Mode → EVM.Input → Nat
  | .input, i => word i 4
  | .output x, _ => x

def answer : Mode → Nat → Nat
  | .input, n => n
  | .output x, _ => x

def charge : Mode → Nat
  | .input => 25
  | .output _ => 20

def purchase (p : Process) (mode : Mode) (eth n : Nat) (s : DSL.State) (tr : Trace) : Model :=
  fun rs => DSL.Exchange.Full.Trade.accept s false rs tr "EthPurchase" p.env.sender.val
    (sold mode (Pure.input p.env)) eth [answer mode n]

private theorem ending (mode : Mode) (d : Snapshot) (eth : Nat) (peer recipient : Address)
    (m : Bytes) (room : 32 ≤ m.length) (load : EVM.read 32 (m.drop 0) = n) :
    ReadPath code d ⟨mode.pc+2+9,mode.stack eth peer recipient [],m⟩ (charge mode)
      ⟨Layout.ethPaid,[sold mode d.input,eth,answer mode n,peer.val,recipient.val],m⟩ := by
  refine plain fun e s _ => ?_
  cases mode
  · have h := Paths.paidI d.input e s eth peer.val recipient.val m room
    rw [load] at h
    simp only [sold,answer,word]
    exact h
  · simp only [sold,answer]; exact Paths.paidO _ _ _ _ _ _ _ _

theorem purchased (h : Live o p o.source)
    (pc : p.cpu.pc = mode.pc+2+9) (stack : p.cpu.stack = mode.stack eth peer recipient [])
    (room : 32 ≤ p.cpu.memory.length) (load : EVM.read 32 p.cpu.memory = n) (j : State) :
    eval j p = Gate.finalResult j p (charge mode+2023)
      (settled p (sold mode (Pure.input p.env)) eth) (.returned (EVM.write 32 (answer mode n))) := by
  have post := ending mode (snapshot p) eth peer recipient p.cpu.memory room ((congrArg (EVM.read 32) (List.drop_zero (l:=p.cpu.memory))).trans load)
  rw [←pc,←stack] at post
  have path := post p h.img rfl rfl
  let q := next p (charge mode) ⟨Layout.ethPaid,[sold mode (snapshot p).input,eth,answer mode n,peer.val,recipient.val],p.cpu.memory⟩ p.journal
  exact path.finish (ethPaid (p:=q) (tail:=[peer.val,recipient.val]) h.img rfl (by simp) room h.rw j)

theorem purchased_check (h : Live o p o.source)
    (pc : p.cpu.pc = mode.pc+2+9) (stack : p.cpu.stack = mode.stack eth peer recipient [])
    (room : 32 ≤ p.cpu.memory.length) (load : EVM.read 32 p.cpu.memory = n) :
    Checks o p tr (purchase p mode eth n o.source tr) := by
  unfold Checks
  rw [purchased h pc stack room load]
  unfold Gate.finalResult
  split
  · exact .fault
  let x := sold mode (Pure.input p.env)
  let v := answer mode n
  let event := DSL.Service.Effect.log "EthPurchase" [p.env.sender.val,x,eth]
  refine Or.inr ⟨[],[],[],.success [v],o.source,[event],.nil,by simp,?_,?_⟩
  · rw [List.append_nil]; rfl
  · change Agrees _ _ _ _ ⟨settled p x eth,.returned (EVM.write 32 v),_,_⟩
    refine ⟨by simp,rfl,h.valid,?_,?_,?_⟩
    · rw [←h.same]; exact h.rep.same rfl
    · rw [←h.same]; simp [settled,writeTransient]
    · exact ⟨p.journal.ledger.state.logs,p.env.sender.val,x,eth,rfl,by rw [←h.same]; rfl⟩

end Hence.Market.Route
