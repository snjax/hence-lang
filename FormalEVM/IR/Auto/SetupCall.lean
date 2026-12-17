import FormalEVM.IR.Auto.SetupPayload
import FormalEVM.IR.Auto.CallWindow
import FormalEVM.IR.Auto.CheckCreated

/-! Connect the selector / word encoder to the actual GAS CALL.
    The child may run any bytecode. No register, journal or observation is
    supplied by the optimizer. A subsequent region checks the response. -/
namespace FormalEVM.IR.Auto.SetupPayload
open World.Execution EVM
set_option maxHeartbeats 600000
set_option maxRecDepth 8000

variable {code boot : Bytes} {pc sig key fuel : Nat} {p : Process} {addr : World.Address}
  {cfg : DSL.AtomicFactory.Config}

private theorem seen {u : Option UInt8} (eq : (u.getD 0).toNat = 0xf1) : u = some 0xf1 := by
  cases u with
  | none => contradiction
  | some b => exact congrArg some (UInt8.toNat_inj.mp eq)

theorem site (ok : checked code pc boot (FactoryABI.selector cfg.setupABI) = true)
    (img : image p = code)
    (cpu : p.cpu = frame code pc boot (FactoryABI.selector cfg.setupABI) addr.val key) :
    AbiCall.Site p addr (FactoryABI.setupData cfg key) [addr.val,key] (offset code pc) 0 := by
  have len : (FactoryABI.setupData cfg key).length = 36 := by simp [FactoryABI.setupData]
  refine ⟨?_,?_,?_,?_,Nat.zero_le _,by simp⟩
  · rw [opcode,img,cpu]
    exact (gasCall ok).1
  · rw [img,cpu]
    exact seen (gasCall ok).2
  · rw [cpu,len]
    rfl
  · rw [cpu,len]
    have arg := setupData (cfg := cfg) ok key
    rw [sliceTaken (fits ok key)] at arg
    exact arg

def prepared (p : Process) (code : Bytes) (pc : Nat) (boot : Bytes)
    (sig : Nat) (addr : World.Address) (key : Nat) :=
  next p (fee code pc boot sig) (frame code pc boot sig addr.val key) p.journal

def invoke (p : Process) (addr : World.Address) (args : Bytes) (rest : List Nat)
    (off : Nat) (entry : State) (n : Nat) :=
  if p.env.gas < AbiCall.fee p addr then some ⟨entry,.exception,0,p.observations⟩
  else if p.journal.depth+1 > 1024 then LocalCreate.drive entry n (AbiCall.declined p addr rest)
  else (run (AbiCall.entry p addr) (AbiCall.child p addr args)).bind
    (fun a => LocalCreate.drive entry n (resume (AbiCall.ticket p addr args rest off 0) a))

theorem drive (ok : checked code pc boot (FactoryABI.selector cfg.setupABI) = true)
    (img : image p = code)
    (cpu : p.cpu = ⟨pc,[addr.val,key],Storage.extend boot 0 boot.length⟩)
    (entry : State) (room : p.env.gas < fuel)
    {result : Option Outcome}
    (tail : let q := prepared p code pc boot (FactoryABI.selector cfg.setupABI) addr key
            fee code pc boot (FactoryABI.selector cfg.setupABI) ≤ p.env.gas →
            ∀ n, q.env.gas < n+2 →
              invoke q addr (FactoryABI.setupData cfg key) [addr.val,key]
                (offset code pc) entry n = result) :
    LocalCreate.drive entry fuel p =
      if p.env.gas < fee code pc boot (FactoryABI.selector cfg.setupABI)
      then some ⟨entry,.exception,0,p.observations⟩ else result := by
  apply LocalCreate.drive_pure (path ok _ _ _) entry p img rfl cpu room
  intro paid n remaining
  let q := prepared p code pc boot (FactoryABI.selector cfg.setupABI) addr key
  have call := site (cfg := cfg) (p := q) (key := key) (addr := addr) ok img rfl
  cases n with
  | zero => omega
  | succ n =>
    cases n with
    | zero =>
      have short : q.env.gas < 2 := Nat.lt_trans remaining (by decide : 1 < 2)
      have fail : LocalCreate.step q = .halt .exception 0 := by
        rw [LocalCreate.step,ite_eq_right,step_gas call.op,advance,ite_eq_left (.inl short)]
        intro eq
        have h := call.op
        rw [opcode,eq] at h
        contradiction
      have sub := tail paid 0 short
      have low := Nat.lt_trans short (Balance.fee_pos q addr)
      change LocalCreate.drive entry 1 q = _
      rw [LocalCreate.drive,fail]
      rw [invoke,ite_eq_left low] at sub
      exact sub
    | succ k => exact (call.drive entry k).trans (tail paid k remaining)

end FormalEVM.IR.Auto.SetupPayload
