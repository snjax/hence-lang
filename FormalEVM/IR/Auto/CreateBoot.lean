import FormalEVM.Proof.Inventory.BootFlexible
import FormalEVM.World.LocalCreate

/-! Verify a zero-value CREATE of a service with no constructor arguments or
    storage writes. This is an internal frame, so no transaction intrinsic
    cost is charged. The parent pays CREATE and memory expansion separately. -/
namespace FormalEVM.IR.Auto.CreateBoot
open EVM Proof.Inventory World.Execution

def emptyPlan : DSL.Inventory.Scheme := ⟨"Service", [], [], []⟩
def noSlot (_ : String) := 0
/- Creation transaction for the parent. Flexible checks the entire initcode
   and the exact runtime, including any embedded revert destination. -/
abbrev checked (boot code : Bytes) := Boot.Flexible.checked emptyPlan noSlot boot code

abbrev receipt (boot code : Bytes) (addr value gas : Nat) (access : Deployment.AccessList) :=
  Boot.Flexible.receipt emptyPlan noSlot boot code addr value gas access

/-- With no constructor writes the access fee is paid once and the execution
    cost is independent of the contract address (represented here by 0). -/
def price (boot code : Bytes) (access : Deployment.AccessList) : Nat :=
  Deployment.base boot + Deployment.accessFee access +
    Boot.Flexible.cost emptyPlan noSlot boot code 0 access + Deployment.deposit code

theorem deploy {boot code : Bytes} (h : checked boot code = true)
    (sender addr value gas : Nat) (access : Deployment.AccessList) :
    Deployment.run boot sender addr value gas access = receipt boot code addr value gas access :=
  Boot.Flexible.runFresh h sender addr value gas access ⟨by simp [emptyPlan], by simp [emptyPlan]⟩

theorem deploy_zero {boot code : Bytes} (h : checked boot code = true)
    (sender addr : Nat) {gas gasUsed : Nat} {access : Deployment.AccessList}
    (exactPrice : price boot code access = gasUsed) (limit : gasUsed ≤ gas) :
    Deployment.run boot sender addr 0 gas access =
      .created code (Deployment.initial addr access) gasUsed := by
  rw [deploy h]
  change Deployment.install gas (Deployment.base boot + Deployment.accessFee access)
    (price boot code access) code (Deployment.initial addr access) = _
  have enough : Deployment.base boot + Deployment.accessFee access ≤ gas := by
    unfold price at exactPrice
    omega
  rw [Deployment.install, ite_eq_right (Nat.not_lt.mpr enough), exactPrice,
    ite_eq_right (Nat.not_lt.mpr limit)]

/- Internal CREATE of the child with the standalone prologue. -/
def exec (rt : Bytes) := 19 + Boot.returnFee rt.length
def need (rt : Bytes) := exec rt + Deployment.deposit rt

variable {initcode rt : Bytes}

theorem run (h : Boot.checked emptyPlan noSlot initcode rt = true)
    (env : Storage.Env) (gas : Nat) (s : Storage.State) :
    Storage.run initcode ⟨[],0⟩ env gas s =
      if gas < exec rt then (.exception,s) else (.done false rt (gas - exec rt),s) := by
  simp only [Boot.checked, Bool.and_eq_true] at h
  obtain ⟨⟨⟨_,head⟩,_⟩,trailer⟩ := h
  change Boot.trailer initcode rt 9 = true at trailer
  obtain ⟨last,halt⟩ := Boot.copy trailer ⟨[],0⟩
  exact Storage.stop (Storage.Path.ofPure ((Boot.entry head).trans last))
    (Storage.step_halt halt) gas

theorem finish (h : Boot.checked emptyPlan noSlot initcode rt = true)
    (p : Process) (j : State) (addr : World.Address) (env : Storage.Env)
    (gas : Nat) (s : Storage.State) :
    LocalCreate.finish p j addr 0 (Storage.run initcode ⟨[],0⟩ env gas s) =
      if gas < need rt then LocalCreate.pushResult p j 0 0 []
      else LocalCreate.pushResult p (LocalCreate.install j p.env.owner addr 0 rt s)
        addr.val (gas - need rt) [] := by
  rw [run h]
  simp only [Boot.checked, Bool.and_eq_true] at h
  have valid := h.1.1.1.2
  unfold need
  split
  · rw [ite_eq_left (by omega : gas < exec rt + Deployment.deposit rt)]
    rfl
  · simp only [LocalCreate.finish, valid, true_and, Nat.sub_sub]
    split <;> split <;> first | rfl | omega

def destination (p : Process) :=
  Create.address p.env.owner (p.journal.ledger.nonce p.env.owner)

def attempted (p : Process) :=
  LocalCreate.attempt p.journal p.env.owner (destination p)

def installed (p : Process) (rt : Bytes) :=
  LocalCreate.install (attempted p) p.env.owner (destination p) 0 rt
    {warm := p.journal.warmSlot (destination p), logs := p.journal.ledger.state.logs,
     refund := p.journal.ledger.state.refund}

theorem installed_image (p : Process) (rt : Bytes) :
    (installed p rt).ledger.code (destination p) = rt ∧
    (installed p rt).ledger.nonce (destination p) = 1 ∧
    (installed p rt).ledger.state.current (destination p) = fun _ => 0 := by
  simp [installed, LocalCreate.install]

/-- Conditions for CREATE to attempt initialization once the opcode is paid.
    No upper bound on the parent's balance or assumption that the child
    starts with zero ETH. -/
structure Ready (p : Process) : Prop where
  writable : p.env.readOnly = false
  depth : p.journal.depth + 1 ≤ 1024
  nonce : p.journal.ledger.nonce p.env.owner < 2^64 - 1
  vacant : p.journal.ledger.nonce (destination p) = 0
  blank : p.journal.ledger.code (destination p) = []

def admissible (p : Process) := decide (
  p.env.readOnly = false ∧ p.journal.depth + 1 ≤ 1024 ∧
  p.journal.ledger.nonce p.env.owner < 2^64 - 1 ∧
  p.journal.ledger.nonce (destination p) = 0 ∧ p.journal.ledger.code (destination p) = [])

theorem ready {p : Process} (h : admissible p = true) : Ready p := by
  obtain ⟨a,b,c,d,e⟩ := of_decide_eq_true h
  exact ⟨a,b,c,d,e⟩

theorem attempted_blank {p : Process} (ready : Ready p) :
    (attempted p).ledger.code (destination p) = [] := ready.blank

def resumed (p : Process) (off size : Nat) (rest : List Nat)
    (j : State) (word gas : Nat) : Process :=
  {p with
    cpu := ⟨p.cpu.pc+1,word :: rest,Storage.extend p.cpu.memory off size⟩
    env := {p.env with gas}
    journal := j
    returnData := []}

/-- Exact parent state at every budget. On child exhaustion only the
    EIP-150 reserve survives, with creator nonce and address warming. -/
def result (p : Process) (off : Nat) (rest : List Nat) (initcode rt : Bytes) : World.Execution.Action :=
  let fee := LocalCreate.cost p.cpu.memory off initcode.length
  let budget := p.env.gas - fee
  if p.env.gas < fee then .halt .exception 0
  else if budget - budget / 64 < need rt then
    .next (resumed p off initcode.length rest (attempted p) 0 (budget / 64))
  else .next (resumed p off initcode.length rest (installed p rt) (destination p).val
    (budget - need rt))

theorem create (h : Boot.checked emptyPlan noSlot initcode rt = true)
    (p : Process) (off : Nat) (rest : List Nat) (ready : Ready p)
    (bytes : slice p.cpu.memory off initcode.length = initcode) :
    LocalCreate.create p 0 off initcode.length rest = result p off rest initcode rt := by
  unfold result
  have small : initcode.length ≤ 49152 := by
    simp only [Boot.checked, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1.1.1.1
  have vacant := ready.vacant
  have blank := ready.blank
  unfold destination at vacant blank
  simp only [LocalCreate.create,ready.writable,Bool.false_eq_true,Nat.not_lt.mpr small,
    Nat.not_lt.mpr ready.depth,Nat.not_lt_zero,Nat.not_le.mpr ready.nonce,vacant,blank,
    ne_eq,not_true_eq_false,false_or,ite_false,bytes,finish h]
  split
  · rfl
  split
  all_goals
    simp only [LocalCreate.pushResult, resumed, ready.writable, installed, attempted,
      destination, Nat.add_zero]
    congr 3
    omega

theorem step (h : Boot.checked emptyPlan noSlot initcode rt = true)
    {p : Process} {off : Nat} {rest : List Nat} (ready : Ready p)
    (op : (image p)[p.cpu.pc]?.getD 0 = 0xf0)
    (stack : p.cpu.stack = 0 :: off :: initcode.length :: rest)
    (bytes : slice p.cpu.memory off initcode.length = initcode) :
    LocalCreate.step p = result p off rest initcode rt := by
  simp only [LocalCreate.step, op, ite_true, stack]
  exact create h p off rest ready bytes

end FormalEVM.IR.Auto.CreateBoot
