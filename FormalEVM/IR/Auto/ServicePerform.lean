import FormalEVM.IR.Region
import FormalEVM.World.GatedStorage
import FormalEVM.World.Send
import FormalEVM.World.BoolReturn
import FormalEVM.World.GateSites

/-! Relocatable CALL and checked reply helpers. The same token subroutine
    supports both transfer and transferFrom and any saved caller stack. -/
namespace FormalEVM.IR.Auto.ServicePayout
open EVM World.Execution
open World hiding Bytes
set_option maxHeartbeats 600000

def checkedTransfer (c : Bytes) (gas reject : Nat) : Bool :=
  Region.sees c (gas+2) [.op 0x15,.lit 1 32,.op 0x3d,.op 0x10,.op 0x17,.op 0x5f,
    .op 0x51,.lit 1 1,.op 0x18,.op 0x17,.lit 1 reject,.op 0x57,.op 0x56]

def checkedSend (c : Bytes) (pc reject : Nat) : Bool :=
  Region.sees c (pc+1) [.op 0x15,.lit 1 reject,.op 0x57]

def check (c : Bytes) (reject perform gas : Nat) : Bool :=
  Region.sees c perform [.op 0x5b,.op 0x5f,.op 0x5f,.op 0x5f,.op 0x54] &&
  decide (gas = perform+5 ∧ (c[gas]?.getD 0).toNat = 0x5a ∧ c[gas+1]? = some 0xf1) &&
  checkedTransfer c gas reject

variable {code : Bytes} {reject perform gas pc : Nat}

theorem guard (h : checkedTransfer code gas reject = true) (gate : Gate.Installed code reject) :
    Transfer.Guard code gas reject := by
  simp only [checkedTransfer,Region.sees,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨a,⟨b,c⟩,d,e,f,g,h,⟨k,l⟩,m,n,⟨q,r⟩,s,t,_⟩ := h
  exact ⟨a,b,c,d,e,f,g,h,k,l,m,n,q,r,s,t,gate.gate.valid,gate.deny⟩

theorem send (h : checkedSend code pc reject = true) (gate : Gate.Installed code reject) :
    Send.Guard code pc reject := by
  simp only [checkedSend,Region.sees,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨a,⟨b,c⟩,d,_⟩ := h
  exact ⟨a,b,c,d,gate.gate.valid,gate.deny.label,gate.deny.offset,gate.deny.size,gate.deny.revert⟩

structure Shared (code : Bytes) (reject perform gas : Nat) : Prop where
  gate : Gate.Installed code reject
  guard : Transfer.Guard code gas reject
  op : (code[gas]?.getD 0).toNat = 0x5a
  call : code[gas+1]? = some 0xf1
  path : ∀ (i : Input) (e : Storage.Env) (s : Storage.State) (r : Transfer.Request)
    (xs : List Nat) (m : Bytes), xs.length ≤ 1017 →
    Storage.Plain code i e ⟨perform,r.size::0::32::xs,m⟩ s (7 + Storage.sloadCost (s.warm 0))
      ⟨gas,s.current 0::0::0::r.size::0::32::xs,m⟩ (s.touch 0)

theorem shared (h : check code reject perform gas = true) (gate : Gate.Installed code reject) :
    Shared code reject perform gas := by
  simp only [check,Region.sees,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨a,b,c,d,e,_⟩,rfl,op,call⟩,g⟩ := h
  refine ⟨gate,guard g gate,op,call,?_⟩
  intro i env s r xs m width
  refine Storage.join (b := ⟨perform+4,0::0::0::r.size::0::32::xs,m⟩) (t := s) ?_
    (Region.load e (by simp; omega))
  refine Storage.first (g := 1) (b := ⟨perform+1,r.size::0::32::xs,m⟩) (t := s)
    (Storage.step_next (by simp only [EVM.step,a])) (by simp; omega) ?_
  refine Storage.first (Storage.step_next (Gate.pushZero b)) (by simp; omega) ?_
  refine Storage.first (Storage.step_next (Gate.pushZero c)) (by simp; omega) ?_
  exact Storage.one (Storage.step_next (Gate.pushZero d)) (by simp; omega)

def cost (p : Process) := 7 + Storage.sloadCost ((project p.journal p.env.owner).warm 0)

def ready (p : Process) (gas : Nat) (token : Address) (r : Transfer.Request) (xs : List Nat) :=
  applyStorage p (cost p) ⟨gas,token.val::0::0::r.size::0::32::xs,r.bytes⟩
    ((project p.journal p.env.owner).touch 0)

/-- Unfunded steps, depth refusal and a child missing from the executable
    model are separate outcomes. The success jump checks a complete true word. -/
def invokeThen (j : State) (p : Process) (gas : Nat) (token : Address) (r : Transfer.Request)
    (ret : Nat) (tail : List Nat) (k : Process → Option Outcome) :=
  let q := ready p gas token r (ret::tail)
  if p.env.gas < cost p then some ⟨j,.exception,0,p.observations⟩
  else if q.env.gas < Transfer.fee q token then some ⟨j,.exception,0,q.observations⟩
  else if q.journal.depth+1 > 1024 then Gate.rejected j (Transfer.declined q token r (ret::tail)) 46
  else (run (Transfer.entry q token) (Transfer.child q token r)).bind
    fun a =>
      let f := Transfer.finish q token r (ret::tail) a
      if decide (Wire.decode .bool a.exit = .value 1) then
        if f.env.gas < 49 then some ⟨j,.exception,0,f.observations⟩
        else k (Gate.back f ret tail 49)
      else Gate.rejected j f 46

def invoke (j : State) (p : Process) (gas : Nat) (token : Address) (r : Transfer.Request)
    (ret : Nat) (tail : List Nat) :=
  invokeThen j p gas token r ret tail (eval j)

variable {p : Process} {token : Address} {r : Transfer.Request} {ret : Nat} {tail xs : List Nat}

theorem Shared.prepared (h : Shared code reject perform gas) (img : image p = code)
    (cpu : p.cpu = ⟨perform,r.size::0::32::xs,r.bytes⟩)
    (fit : r.amount < 2^256) (slot : (project p.journal p.env.owner).current 0 = token.val)
    (width : xs.length ≤ 1017) :
    let q := ready p gas token r xs
    Gate.Linear p (cost p) q ∧ Transfer.Site q token r xs := by
  constructor
  · apply Gate.Linear.storage
    rw [img,cpu,← slot]
    exact h.path _ _ _ r xs _ width
  · have eq : image (ready p gas token r xs) = code := img
    have pc : (ready p gas token r xs).cpu.pc = gas := rfl
    refine ⟨?_,?_,rfl,⟨[],(List.append_nil _).symm⟩,width,fit⟩
    · rw [opcode,eq,pc]; exact h.op
    · rw [eq,pc]; exact h.call

theorem Shared.checked (h : Shared code reject perform gas) (img : image p = code)
    (cpu : p.cpu = ⟨perform,r.size::0::32::ret::tail,r.bytes⟩)
    (fit : r.amount < 2^256) (slot : (project p.journal p.env.owner).current 0 = token.val)
    (width : (ret::tail).length ≤ 1017) (valid : ret ∈ jumpdests code) (j : State) :
    eval j p = invoke j p gas token r ret tail := by
  obtain ⟨path,site⟩ := h.prepared img cpu fit slot width
  unfold invoke invokeThen
  dsimp only
  split
  · exact path.low (by assumption) j
  next enough =>
    rw [path.paid (Nat.le_of_not_lt enough) j]
    have same : image (ready p gas token r (ret::tail)) = code := img
    apply site.checked (reject := reject)
    · rw [same]; exact h.guard
    · rw [same]; exact valid

/-- Replace the continuation only on actual, accepted token receipts.
    Retain the child outcome in the premise so that the next segment can
    prove its image, memory and journal facts on exactly this execution. -/
theorem continuedPaid {j : State} {k : Process → Option Outcome}
    (cont : let q := ready p gas token r (ret::tail)
      ∀ a, run (Transfer.entry q token) (Transfer.child q token r) = some a →
        Wire.decode .bool a.exit = .value 1 →
        49 ≤ (Transfer.finish q token r (ret::tail) a).env.gas →
        let b := Gate.back (Transfer.finish q token r (ret::tail) a) ret tail 49
        eval j b = k b) :
    invoke j p gas token r ret tail = invokeThen j p gas token r ret tail k := by
  let q := ready p gas token r (ret::tail)
  unfold invoke invokeThen
  dsimp only
  split
  · rfl
  split
  · rfl
  split
  · rfl
  cases ran : run (Transfer.entry q token) (Transfer.child q token r) with
  | none => rfl
  | some a =>
    simp only [Option.bind_some,decide_eq_true_eq]
    split
    next ok =>
      split
      · rfl
      next paid => exact cont a ran ok (Nat.le_of_not_lt paid)
    · rfl

theorem Shared.sendLocked (h : Shared code reject perform gas) (img : image p = code) (owner : p.env.codeAt = p.env.owner)
    (busy : Gate.locked p.journal p.env.owner) (to : Address) (n : Nat) :
    let j := Send.entry p to n
    Gate.locked j p.env.owner ∧ ∀ a, run j (Send.child p to n) = some a →
      Gate.Covered p.env.owner j (Send.child p to n) a := by
  intro j
  have codes : j.ledger.code = p.journal.ledger.code := by
    simp only [j,Send.entry,Calls.Ledger.transfer]; split <;> rfl
  have transient : j.ledger.state.transient = p.journal.ledger.state.transient := by
    simp only [j,Send.entry,Calls.Ledger.transfer]; split <;> rfl
  have gate : Gate.Installed (j.ledger.code p.env.owner) reject := by
    rw [codes,← owner]; change Gate.Installed (image p) reject; rw [img]; exact h.gate
  have held : Gate.locked j p.env.owner := by
    rw [Gate.locked, transient]; exact busy
  exact ⟨held, fun _ ran => Gate.covered (j:=j) gate held (fun e => e) ran⟩


theorem Shared.transferLocked (h : Shared code reject perform gas)
    (img : image p = code) (owner : p.env.codeAt = p.env.owner)
    (busy : Gate.locked p.journal p.env.owner) {a : Outcome}
    (ran : run (Transfer.entry p token) (Transfer.child p token r) = some a) (rest : List Nat) :
    Gate.Covered p.env.owner (Transfer.entry p token) (Transfer.child p token r) a ∧
    Gate.Interval p (Transfer.finish p token r rest a) := by
  have gate : Gate.Installed (p.journal.ledger.code p.env.owner) reject := by
    rw [← owner]; change Gate.Installed (image p) reject; rw [img]; exact h.gate
  exact Gate.transfer gate busy ran rest

end FormalEVM.IR.Auto.ServicePayout
