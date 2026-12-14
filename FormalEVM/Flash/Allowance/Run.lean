import FormalEVM.Flash.Allowance.Code

namespace FormalEVM.Flash.Allowance
open Grant (config slot constructor)
open World World.Calls World.Execution
set_option maxRecDepth 16000
set_option maxHeartbeats 800000

variable (n : Nat) (a : Address)

def paused (j : State) (creator : Address) : Process :=
  ⟨{constructor a creator with gas := 27326},⟨37,[],memory n⟩,j.touch 30,[],[]⟩

def child : Frame := ⟨30,30,a,0,(packet n).data,30000,false⟩

def ticket (j : State) (creator : Address) : Call :=
  ⟨paused n a j creator,⟨.call 0,30,30000,28,68,0,0,[]⟩,child n a⟩

def atOpcode (j : State) (creator : Address) :=
  next (start j (constructor a creator)) 74 (atCall n) j

structure Ready (n : Nat) (a : Address) (j : State) : Prop where
  word : n < EVM.modulus
  nz : a.val ≠ 0
  installed : j.ledger.code 0 = init n
  empty : j.ledger.code a = []
  token : j.ledger.code 30 = Token.code
  depth : j.depth = 0
  cold : j.warm 30 = false
  fresh : j.ledger.state.current 30 (slot a) = 0
  original : j.ledger.state.original 30 (slot a) = 0
  key : j.warmSlot 30 (slot a) = false

variable {j : State} (creator : Address)

theorem enter (h : Ready n a j) :
    beginCall (atOpcode n a j creator) = .entered (ticket n a j creator) := by
  let p := atOpcode n a j creator
  let m := (ticket n a j creator).msg
  have parsed : parse ((p.journal.ledger.code p.env.codeAt)[p.cpu.pc]?.getD 0)
      p.cpu.stack = .call m := by
    change parse ((j.ledger.code 0)[36]?.getD 0) _ = _
    rw [h.installed]; rfl
  have len : (memory n).length = 96 := by simp [memory]
  have len2 : m.memorySize (memory n) = 96 := by
    rw [Message.memorySize,len]
    change 32 * EVM.words (max 96 (max (endOf 28 68) (endOf 0 0))) = 96
    decide
  have price : overhead p m = 2600 := by
    change EVM.memCost (m.memorySize (memory n)) - EVM.memCost (memory n).length +
      (if j.warm 30 then 100 else 2600) + 0 = _
    rw [h.cold,len2,len]
    decide
  have noRefusal : ¬(p.journal.depth + 1 > 1024 ∨ p.journal.ledger.balance p.env.owner < m.transfer) := by
    change ¬(j.depth + 1 > 1024 ∨ j.ledger.balance a < 0)
    rw [h.depth]; simp
  have saved : EVM.slice p.cpu.memory 0 (m.memorySize p.cpu.memory) = memory n := by
    change EVM.slice (memory n) 0 (m.memorySize (memory n)) = memory n
    simp [EVM.slice,len2,len,List.take_of_length_le]
  unfold beginCall
  change (match parse ((p.journal.ledger.code p.env.codeAt)[p.cpu.pc]?.getD 0) p.cpu.stack with
    | .unsupported => Begin.unsupported
    | .underflow => Begin.exception
    | .call msg => invoke p msg) = _
  rw [parsed]
  change invoke p m = _
  have frame : p.env.child m.kind m.target (EVM.slice (memory n) m.inOffset m.inSize)
      (forwarded (p.env.gas - 2600) m.requested + stipend m) = some (child n a) := by
    have funded : forwarded (p.env.gas - 2600) m.requested + stipend m = 30000 := by
      change forwarded (59926 - 2600) 30000 + 0 = 30000
      decide
    rw [funded]
    rfl
  simp only [invoke,price,saved,frame,noRefusal,ite_false]
  rw [ite_eq_right (by change ¬(59926 < 2600);decide),
    show forwarded (p.env.gas - 2600) m.requested = 30000 by
      change forwarded (59926 - 2600) 30000 = 30000; decide,
    show p.env.gas - 2600 - 30000 = 27326 by change 59926 - 2600 - 30000 = 27326; decide]
  rfl

def updated (j : State) : EVM.Storage.State :=
  Token.approveAfter (config a (j.ledger.state.original 30)) (project j 30) 256 n

def approved (j : State) : State := patch (j.touch 30) 30 (updated n a j)

def reply (j : State) : Outcome :=
  ⟨{approved n a j with depth := j.depth+1},.returned (EVM.write 32 1),replyGas n,[]⟩

theorem body (h : Ready n a j) :
    run (ticket n a j creator).entry (child n a) = some (reply n a j) := by
  have localExec : localRun (ticket n a j creator).entry (child n a) =
      (.done false (EVM.write 32 1) (replyGas n),updated n a j) := by
    change EVM.Storage.run (j.ledger.code 30) (packet n) (config a (j.ledger.state.original 30))
      30000 (project j 30) = _
    rw [h.token]
    exact approve n a h.word h.nz _ _ h.key h.fresh h.original
  exact (of_storage rfl localExec rfl).1

def completed (j : State) : Outcome :=
  ⟨approved n a j,.returned Client.code,27326 + replyGas n - 47,[⟨.call 0,child n a,.returned (EVM.write 32 1),replyGas n⟩]⟩

theorem execute (h : Ready n a j) :
    run j (constructor a creator) = some (completed n a j) := by
  have first : Path (start j (constructor a creator)) (atOpcode n a j creator) := by
    apply Path.pure _ (by change 74 ≤ 60000; decide)
    change EVM.Path (j.ledger.code 0) ⟨[],0⟩ {} 74 (atCall n)
    rw [h.installed]
    exact prefixPath n
  have entered := Path.enter (enter n a creator h) (body n a creator h)
    (replyGas_bound n).2
  let q := resume (ticket n a j creator) (reply n a j)
  have last : Path q (next q 47 ready q.journal) := by
    apply Path.pure _ (by change 47 ≤ 27326 + replyGas n; omega)
    change EVM.Path (j.ledger.code 0) ⟨[],0⟩ (resumed n) 47 ready
    rw [h.installed]
    exact suffixPath n
  apply run_of_path rfl ((first.trans entered).trans last)
  let p := next q 47 ready q.journal
  have ok : EVM.step (image p) (Pure.input p.env) p.cpu = .halt 0 false Client.code := by
    change EVM.step (j.ledger.code 0) ⟨[],0⟩ ready = _
    rw [h.installed]
    exact finish n
  exact halt (halt_pure ok (Nat.zero_le _)) j

end FormalEVM.Flash.Allowance
