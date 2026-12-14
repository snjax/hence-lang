import FormalEVM.Flash.GrantCode

namespace FormalEVM.Flash.Grant
open World World.Calls World.Execution
set_option maxRecDepth 16000
set_option maxHeartbeats 800000

variable (a : Address)

/-- Creation frame with fresh owner a. Code address 0 is an execution-local
    slot for the initcode. The public code at a stays empty until RETURN and
    deposit. Its only child uses the literal token code at 30. -/
def constructor (creator : Address) : Frame := ⟨a,0,creator,0,[],60000,false⟩

def paused (j : State) (creator : Address) : Process :=
  ⟨{constructor a creator with gas := 27332},⟨35,[],memory⟩,j.touch 30,[],[]⟩

def child : Frame := ⟨30,30,a,0,packet.data,30000,false⟩

def ticket (j : State) (creator : Address) : Call :=
  ⟨paused a j creator,⟨.call 0,30,30000,28,68,0,0,[]⟩,child a⟩

def atOpcode (j : State) (creator : Address) :=
  next (start j (constructor a creator)) 68 atCall j

structure Ready (a : Address) (j : State) : Prop where
  nz : a.val ≠ 0
  installed : j.ledger.code 0 = init
  empty : j.ledger.code a = []
  token : j.ledger.code 30 = Token.code
  depth : j.depth = 0
  cold : j.warm 30 = false
  fresh : j.ledger.state.current 30 (slot a) = 0
  original : j.ledger.state.original 30 (slot a) = 0
  key : j.warmSlot 30 (slot a) = false

variable {j : State} (creator : Address)

theorem enter (h : Ready a j) :
    beginCall (atOpcode a j creator) = .entered (ticket a j creator) := by
  let p := atOpcode a j creator
  let m := (ticket a j creator).msg
  have parsed : parse ((p.journal.ledger.code p.env.codeAt)[p.cpu.pc]?.getD 0)
      p.cpu.stack = .call m := by
    change parse ((j.ledger.code 0)[34]?.getD 0) _ = _
    rw [h.installed]; rfl
  have len : memory.length = 96 := by decide +kernel
  have len2 : m.memorySize memory = 96 := by
    rw [Message.memorySize,len]
    change 32 * EVM.words (max 96 (max (endOf 28 68) (endOf 0 0))) = 96
    decide
  have price : overhead p m = 2600 := by
    change EVM.memCost (m.memorySize memory) - EVM.memCost memory.length +
      (if j.warm 30 then 100 else 2600) + 0 = _
    rw [h.cold,len2,len]
    decide
  have noRefusal : ¬(p.journal.depth + 1 > 1024 ∨ p.journal.ledger.balance p.env.owner < m.transfer) := by
    change ¬(j.depth + 1 > 1024 ∨ j.ledger.balance a < 0)
    rw [h.depth]; simp
  have saved : EVM.slice p.cpu.memory 0 (m.memorySize p.cpu.memory) = memory := by
    change EVM.slice memory 0 (m.memorySize memory) = memory
    rw [len2]
    decide +kernel
  unfold beginCall
  change (match parse ((p.journal.ledger.code p.env.codeAt)[p.cpu.pc]?.getD 0) p.cpu.stack with
    | .unsupported => Begin.unsupported
    | .underflow => Begin.exception
    | .call msg => invoke p msg) = _
  rw [parsed]
  change invoke p m = _
  have frame : p.env.child m.kind m.target (EVM.slice memory m.inOffset m.inSize)
      (forwarded (p.env.gas - 2600) m.requested + stipend m) = some (child a) := by
    have funded : forwarded (p.env.gas - 2600) m.requested + stipend m = 30000 := by
      change forwarded (59932 - 2600) 30000 + 0 = 30000
      decide
    rw [funded]
    rfl
  simp only [invoke,price,saved,frame,noRefusal,ite_false]
  rw [ite_eq_right (by change ¬(59932 < 2600);decide),
    show forwarded (p.env.gas - 2600) m.requested = 30000 by
      change forwarded (59932 - 2600) 30000 = 30000; decide,
    show p.env.gas - 2600 - 30000 = 27332 by change 59932 - 2600 - 30000 = 27332; decide]
  rfl

def updated (j : State) : EVM.Storage.State :=
  Token.approveAfter (config a (j.ledger.state.original 30)) (project j 30) 256 limit

def approved (j : State) : State := patch (j.touch 30) 30 (updated a j)

def reply (j : State) : Outcome :=
  ⟨{approved a j with depth := j.depth+1},.returned (EVM.write 32 1),5832,[]⟩

theorem body (h : Ready a j) :
    run (ticket a j creator).entry (child a) = some (reply a j) := by
  have localExec : localRun (ticket a j creator).entry (child a) =
      (.done false (EVM.write 32 1) 5832,updated a j) := by
    change EVM.Storage.run (j.ledger.code 30) packet (config a (j.ledger.state.original 30))
      30000 (project j 30) = _
    rw [h.token]
    exact approve a h.nz _ _ h.key h.fresh h.original
  exact (of_storage rfl localExec rfl).1

def completed (j : State) : Outcome :=
  ⟨approved a j,.returned Client.code,33117,[⟨.call 0,child a,.returned (EVM.write 32 1),5832⟩]⟩

theorem execute (h : Ready a j) :
    run j (constructor a creator) = some (completed a j) := by
  have first : Path (start j (constructor a creator)) (atOpcode a j creator) := by
    apply Path.pure _ (by change 68 ≤ 60000; decide)
    change EVM.Path (j.ledger.code 0) ⟨[],0⟩ {} 68 atCall
    rw [h.installed]
    exact prefixPath
  have entered := Path.enter (enter a creator h) (body a creator h)
    (by change 5832 ≤ 30000; decide)
  let q := resume (ticket a j creator) (reply a j)
  have last : Path q (next q 47 ready q.journal) := by
    apply Path.pure _ (by change 47 ≤ 33164; decide)
    change EVM.Path (j.ledger.code 0) ⟨[],0⟩ resumed 47 ready
    rw [h.installed]
    exact suffixPath
  apply run_of_path rfl ((first.trans entered).trans last)
  let p := next q 47 ready q.journal
  have ok : EVM.step (image p) (Pure.input p.env) p.cpu = .halt 0 false Client.code := by
    change EVM.step (j.ledger.code 0) ⟨[],0⟩ ready = _
    rw [h.installed]
    exact finish
  exact halt (halt_pure ok (Nat.zero_le _)) j

end FormalEVM.Flash.Grant
