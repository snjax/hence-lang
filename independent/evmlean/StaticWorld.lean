import StaticMemory

namespace FormalEVM.Bridge.Pure.Static
open Ethereum (State UInt256)
open FormalEVM.EVM
open FormalEVM.World (Address)
open FormalEVM.World.Execution (Process)
open FormalEVM.Proof

structure Aligned (s : State) (p : Process) (a : Address) : Prop where
  gasEq : gas s = p.env.gas
  depth : s.executionEnv.depth.val = p.journal.depth
  warm : s.substate.accessedAccounts.contains a = p.journal.warm a
  cpu : frame s = p.cpu
  active : s.machineState.activeWords = ⟨3⟩

structure Resumed (s t : State) (a : Address) (q : Process) : Prop where
  gasEq : gas t = q.env.gas
  accounts : t.accountMap = s.accountMap
  substate : t.substate = s.substate.addAccessedAccount a
  env : t.executionEnv = s.executionEnv
  pc : (frame t).pc = q.cpu.pc
  stack : (frame t).stack = q.cpu.stack
  memory : (frame t).memory ++ List.replicate 28 0 = q.cpu.memory
  active : t.machineState.activeWords = ⟨3⟩
  data : t.machineState.returnData.data.toList = q.returnData

variable {s : State} {p : Process} {a : Address} {raw : Bytes}

theorem Aligned.priceEq (h : Aligned s p a) : price s a = LibraryCall.fee p a := by
  unfold price LibraryCall.fee
  rw [h.warm]

theorem Aligned.grantEq (h : Aligned s p a) : grant s a = LibraryCall.grant p a := by
  unfold grant LibraryCall.grant World.Calls.forwarded
  rw [h.priceEq,h.gasEq]
  exact (Nat.min_eq_right (Nat.le_trans (Nat.sub_le _ _) (Nat.sub_le _ _))).symm

theorem Aligned.ready (h : Aligned s p a) (op : (image s)[p.cpu.pc]? = some 0xfa)
    (stack : p.cpu.stack = [p.env.gas, a.val, 0, 68, 0, 32]) : Ready s (.ofNat a.val) := by
  refine ⟨by rw [h.cpu]; exact op, ?_, h.active⟩
  have inj : Function.Injective UInt256.toNat := fun _ _ eq => (Word.eq_nat _ _).mpr eq
  apply List.map_injective_iff.mpr inj
  have src : s.machineState.stack.map UInt256.toNat = p.cpu.stack :=
    congrArg Frame.stack h.cpu
  have small : a.val < 2^256 := Nat.lt_trans a.isLt (by decide)
  rw [src, stack, ←h.gasEq]
  simp only [List.map_cons, List.map_nil, UInt256.toNat_ofNat_of_lt small]
  rfl

theorem Aligned.argsEq (h : Aligned s p a) (mem : p.cpu.memory = LibraryCall.mem raw) :
    args s = LibraryCall.args raw := by
  have src : s.machineState.memory.data.toList = p.cpu.memory := congrArg Frame.memory h.cpu
  rw [args, src, mem, LibraryCall.mem_eq]
  have count := LibraryCall.args_length raw
  rw [slice, List.drop_zero, List.take_of_length_le count.le,count,Nat.sub_self,
    List.replicate_zero,List.append_nil]
  rfl

theorem Aligned.replyEq (h : Aligned s p a) (raw : Bytes) (b : Bill) :
    let r := reply s.executionEnv.depth.val (grant s a) b
    let l := LibraryCall.reply p a raw b
    price s a + r.spent = l.paid ∧ r.success = l.success ∧ r.output = l.output := by
  have depth : s.executionEnv.depth.val = 1024 ↔ p.journal.depth + 1 > 1024 := by
    have := h.depth
    omega
  simp only [reply,LibraryCall.reply,h.priceEq,h.grantEq, depth]
  split
  · exact ⟨Nat.add_zero _, rfl, rfl⟩
  · split <;> exact ⟨rfl,rfl,rfl⟩

theorem Aligned.resumed (h : Aligned s p a) (mem : p.cpu.memory = LibraryCall.mem raw)
    (small : s.machineState.pc.toNat + 1 < modulus)
    (b : Bill) (width : b.data = [] ∨ b.data.length = 32) :
    Resumed s (after s a b) a (LibraryCall.next p a raw b) := by
  obtain ⟨paid, ok, output⟩ := h.replyEq raw b
  have src : s.machineState.memory.data.toList = p.cpu.memory := congrArg Frame.memory h.cpu
  have span : (reply s.executionEnv.depth.val (grant s a) b).output = [] ∨
      (reply s.executionEnv.depth.val (grant s a) b).output.length = 32 := by
    unfold reply
    split
    · exact .inl rfl
    · split
      · exact .inl rfl
      · exact width
  refine ⟨?_,rfl,rfl,rfl,?_,?_,?_,h.active,?_⟩
  · simp only [after,gas, Ethereum.Sat256.subNat_toNat,paid]
    exact congrArg (· - (LibraryCall.reply p a raw b).paid) h.gasEq
  · have pc : s.machineState.pc.toNat = p.cpu.pc := congrArg Frame.pc h.cpu
    rw [pc] at small
    simp only [frame,after,Word.add,show (⟨1⟩ : UInt256).toNat = 1 from rfl,
      Nat.mod_eq_of_lt small,pc]
    rfl
  · simp only [frame,after,ok,LibraryCall.next,List.map_cons,List.map_nil]
    split <;> rfl
  · exact (copied _ _ _ (src.trans mem) span).trans (by rw [output]; rfl)
  · simp only [after,packed_list,output]
    rfl

/-- The reference step at the actual opcode returns exactly the state required
    by a local caller's continuation, modulo trailing zero allocation. -/
theorem invoke {rt : Bytes} {quote : Input → Bill}
    (lib : Implements rt quote) (inst : Installed s.accountMap a rt)
    (h : Aligned s p a) (mem : p.cpu.memory = LibraryCall.mem raw)
    (op : (image s)[p.cpu.pc]? = some 0xfa) (small : (image s).length < modulus)
    (stack : p.cpu.stack = [p.env.gas, a.val, 0, 68, 0, 32])
    (width : ∀ i, (quote i).data = [] ∨ (quote i).data.length = 32) :
    ∃ t, refStep s = (if p.env.gas < LibraryCall.fee p a then .error .OutOfGass
          else .ok (t, .none)) ∧
      Resumed s t a (LibraryCall.next p a raw (quote (LibraryCall.args raw))) := by
  have loaded := h.ready op stack
  have actual := step lib inst loaded (addrWord a)
  rw [h.gasEq,h.priceEq,h.argsEq mem] at actual
  exact ⟨_,actual,h.resumed mem (pcSmall small loaded.op) _ (width _)⟩

theorem invoiceWidth (rs : List LibraryABI.Row) (early unknown : Input → Nat) (i : Input) :
    let b := LibraryABI.invoice rs early unknown i
    b.data = [] ∨ b.data.length = 32 := by
  unfold LibraryABI.invoice
  split
  · split
    · unfold LibraryABI.charge
      split
      · exact .inr (write_length _ _)
      · exact .inl rfl
    · exact .inl rfl
  · exact .inl rfl

variable {c : DSL.Contract} {init rt : Bytes} {base total : Nat} {early unknown : Input → Nat}
    {rs : List LibraryABI.Row}

def Coupled (_ : LibraryABI.Certified c init rt base total early unknown rs) : Prop :=
  ∀ (s : State) (p : Process) (a : Address) (raw : Bytes),
    Aligned s p a → image s = World.Execution.image p → (image s).length < modulus →
    (World.Execution.image p)[p.cpu.pc]? = some 0xfa →
    p.cpu.stack = [p.env.gas, a.val, 0, 68, 0, 32] → p.cpu.memory = LibraryCall.mem raw →
    World.Calls.precompile a = false → p.journal.ledger.code a = rt →
    (∃ acc, s.accountMap.get? a = some acc ∧ acc.code.data.toList = rt) →
    let q := LibraryCall.next p a raw (LibraryABI.invoice rs early unknown (LibraryCall.args raw))
    if p.env.gas < LibraryCall.fee p a then
      refStep s = .error .OutOfGass ∧
        ∀ entry, World.Execution.eval entry p = some ⟨entry,.exception,0,p.observations⟩
    else World.Execution.Path p q ∧ ∃ t, refStep s = .ok (t,.none) ∧ Resumed s t a q

theorem coupled (cert : LibraryABI.Certified c init rt base total early unknown rs)
    (lib : Implements rt (LibraryABI.invoice rs early unknown)) : Coupled cert := by
  intro s p a raw h code small op stack memory native localCode acc q
  obtain ⟨t,call,same⟩ := invoke lib ⟨ordinary native,acc⟩ h memory (by rw [code]; exact op)
    small stack (invoiceWidth _ _ _)
  split
  next low =>
    rw [ite_eq_left low] at call
    exact ⟨call,LibraryCall.short op stack memory low⟩
  next funded =>
    rw [ite_eq_right funded] at call
    exact ⟨LibraryCall.checked cert op stack memory native localCode (Nat.le_of_not_lt funded),
      t,call,same⟩

end FormalEVM.Bridge.Pure.Static
