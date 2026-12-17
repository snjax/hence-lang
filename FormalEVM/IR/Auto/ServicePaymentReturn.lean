import FormalEVM.IR.Auto.ServiceCollector
import FormalEVM.IR.Auto.ServiceLiquidityLogs

/-! Shared postcondition for ERC20 call continuations. The return PC and
    stack are parameters of the lifter. Preserve the actual journal and
    observation history across callbacks. -/
namespace FormalEVM.IR.Auto.ServiceReceipt
open EVM World.Execution ServiceCharge
open World hiding Bytes
set_option maxRecDepth 12000
set_option maxHeartbeats 600000

structure Frame (code : Bytes) (ret : Nat) (tail : List Nat) (b : Process) : Prop where
  img : image b = code
  cpu : b.cpu = ⟨ret,tail,b.cpu.memory⟩
  space : 96 ≤ b.cpu.memory.length
  rw : b.env.readOnly = false

def Closes (code : Bytes) (ret : Nat) (tail : List Nat) (j : State) (k : Continuation) :=
  ∀ b, Frame code ret tail b → eval j b = k b

variable {code : Bytes} {reject collect perform gas ret : Nat} {p : Process}
  {token : Address} {tail : List Nat} {m : Bytes} {r : Transfer.Request}
  {raw : List Nat} {deps : DSL.Service.Imports} {issued removed done reply : Nat}

theorem frameOfReturned (h : ServicePayout.Shared code reject perform gas)
    (img : image p = code) (cpu : p.cpu = ⟨perform,r.size::0::32::ret::tail,r.bytes⟩)
    (fit : r.amount < 2^256) (slot : (project p.journal p.env.owner).current 0 = token.val)
    (width : (ret::tail).length ≤ 1017) (rw : p.env.readOnly = false)
    {b : Process} (ok : Returned (ServicePayout.ready p gas token r (ret::tail)) token r ret tail b) :
    Frame code ret tail b := by
  let q := ServicePayout.ready p gas token r (ret::tail)
  have site : Transfer.Site q token r (ret::tail) := (h.prepared img cpu fit slot width).2
  obtain ⟨a,ran,_,_,rfl⟩ := ok
  refine ⟨(Transfer.image_eq ran (ret::tail)).trans img,rfl,?_,rw⟩
  change 96 ≤ (Transfer.memory q a.exit).length
  rw [site.memory_length]
  change 96 ≤ 32 * EVM.words r.bytes.length
  rw [Transfer.Request.bytes_length]
  cases r <;> simp only [Transfer.Request.size] <;> decide

theorem link (h : ServicePayout.Shared code reject perform gas)
    (img : image p = code) (cpu : p.cpu = ⟨perform,r.size::0::32::ret::tail,r.bytes⟩)
    (fit : r.amount < 2^256) (slot : (project p.journal p.env.owner).current 0 = token.val)
    (width : (ret::tail).length ≤ 1017) (rw : p.env.readOnly = false)
    {j : State} {k : Continuation} (nextBlock : Closes code ret tail j k) :
    ServicePayout.invoke j p gas token r ret tail = finishWith j p gas token r ret tail k := by
  exact withContinuation j k fun b ok =>
    nextBlock b (frameOfReturned h img cpu fit slot width rw ok)

theorem issue (h : ServiceCharge.Certificate code reject collect perform gas)
    (logs : ServiceLiquidityLogs.Certificate raw deps code issued removed done reply)
    {tokens minted : Nat} (img : image p = code)
    (cpu : p.cpu = ⟨collect,tokens::issued::tokens::minted::tail,m⟩)
    (mem : m.length = 64) (fit : tokens < 2^256)
    (slot : (project p.journal p.env.owner).current 0 = token.val)
    (room : tail.length ≤ 1014) (rw : p.env.readOnly = false) (j : State) :
    eval j p = outcome j p perform gas issued tokens token (tokens::minted::tail)
      (ServiceLiquidityLogs.issueResult raw deps code issued tokens minted j) := by
  have width : (issued::tokens::minted::tail).length ≤ 1017 := by simp; omega
  have path : Gate.Linear p 51 (packed p perform issued tokens (tokens::minted::tail)) :=
    ServiceCollect.prepared h.collector img cpu mem width
  unfold outcome
  split
  · exact path.low (by assumption) j
  next enough =>
    rw [path.paid (Nat.le_of_not_lt enough) j,
      h.shared.checked (p := packed p perform issued tokens (tokens::minted::tail))
        (r := request p tokens) img rfl fit slot width logs.destinations.1 j]
    refine link (p := packed p perform issued tokens (tokens::minted::tail))
      (r := request p tokens) h.shared img rfl fit slot width rw ?_
    exact fun _ b => logs.issue b.img b.cpu (by omega) b.space b.rw j

end FormalEVM.IR.Auto.ServiceReceipt
