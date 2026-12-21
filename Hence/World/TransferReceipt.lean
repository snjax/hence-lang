import Hence.World.TransferCall
import Hence.World.LogHistory

namespace Hence.World.Execution.Transfer
open Calls
set_option maxRecDepth 8000
set_option maxHeartbeats 680000

variable {p : Process} {token : Address} {r : Request} {rest : List Nat} {a : Outcome}

theorem metered (ran : run (entry p token) (child p token r) = some a) :
    a.gasLeft ≤ grant p token := Execution.metered ran

theorem shape (p : Process) (token : Address) (r : Request) (rest : List Nat) (a : Outcome) :
    (finish p token r rest a).cpu =
      ⟨p.cpu.pc+2,(if a.exit.success then 1 else 0)::rest,memory p a.exit⟩ := rfl

@[simp] theorem returnData (p : Process) (token : Address) (r : Request) (rest : List Nat) (a : Outcome) :
    (finish p token r rest a).returnData = data a.exit := rfl

@[simp] theorem depth (p : Process) (token : Address) (r : Request) (rest : List Nat) (a : Outcome) :
    (finish p token r rest a).journal.depth = p.journal.depth := rfl

theorem exactGas (ran : run (entry p token) (child p token r) = some a) (rest : List Nat) :
    (finish p token r rest a).env.gas =
      p.env.gas - (fee p token + (grant p token - a.gasLeft)) := by
  have charged := metered ran
  have reserved : grant p token ≤ p.env.gas - fee p token := Balance.grant_le p token
  change p.env.gas - fee p token - grant p token + a.gasLeft = _
  omega

theorem spent (ran : run (entry p token) (child p token r) = some a) (rest : List Nat) :
    (finish p token r rest a).env.gas ≤ p.env.gas - fee p token := by
  rw [exactGas ran]
  omega

theorem observed (p : Process) (token : Address) (r : Request) (rest : List Nat) (a : Outcome) :
    (finish p token r rest a).observations =
      p.observations ++ (⟨.call 0,child p token r,a.exit,a.gasLeft⟩ :: a.observed) := rfl

/-- This commit happens at CALL return, even for a malformed result or false.
    A subsequent parent REVERT is a different rollback boundary. -/
theorem committed (ok : a.exit.success = true) :
    (finish p token r rest a).journal = {a.pending with depth := p.journal.depth} := by
  simp [finish,Attempt.finish,ok]

theorem rollback (failed : a.exit.success = false) :
    (finish p token r rest a).journal = p.journal.touch token := by
  simp only [finish,a.rollback _ failed]
  rfl

theorem image_eq (ran : run (entry p token) (child p token r) = some a) (rest : List Nat) :
    image (finish p token r rest a) = image p := by
  have code := (watchRun (protect := fun _ _ _ => True) (fun _ _ => True.intro) rfl ran).2.2
  cases ok : a.exit.success with
  | false => rw [image,rollback ok]; rfl
  | true => rw [image,committed ok]; exact congrFun code _

theorem static (ran : run (entry p token) (child p token r) = some a) (rest : List Nat)
    (ro : p.env.readOnly = true) :
    (finish p token r rest a).journal.ledger = p.journal.ledger ∧
      ∀ o ∈ a.observed, o.frame.readOnly = true := by
  have obs := readOnly ran ro
  refine ⟨?_,obs.2⟩
  simp only [finish,Attempt.finish]
  split
  · exact obs.1
  · rfl

theorem declined_journal (p : Process) (token : Address) (r : Request) (rest : List Nat) :
    (declined p token r rest).journal = p.journal.touch token :=
  rollback (r:=r) (rest:=rest) (a := stop p token) rfl

theorem declined_gas (p : Process) (token : Address) (r : Request) (rest : List Nat) :
    (declined p token r rest).env.gas = p.env.gas - fee p token :=
  Nat.sub_add_cancel (Balance.grant_le p token)

theorem declined_cpu (p : Process) (token : Address) (r : Request) (rest : List Nat) :
    (declined p token r rest).cpu = ⟨p.cpu.pc+2,0::rest,buffer p⟩ := rfl

private theorem front (xs ys : Bytes) :
    EVM.read xs.length (xs ++ ys) = EVM.read xs.length xs := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp [EVM.read,ih]

/-- A full first word copied to offset zero is independent of prior
    memory and of any extra bytes returned or copied by the callee. -/
theorem copiedWord (m : Bytes) (e : Exit) {n : Nat} (width : 32 ≤ n)
    (full : 32 ≤ (data e).length) :
    EVM.read 32 (EVM.put m 0 ((data e).take n)) = EVM.read 32 (data e) := by
  have fit : 32 ≤ ((data e).take n).length := by rw [List.length_take]; omega
  have nonempty : ((data e).take n).isEmpty = false :=
    List.isEmpty_eq_false_iff.mpr (fun bad => by rw [bad] at fit; contradiction)
  have headWord (bs : Bytes) (h : 32 ≤ bs.length) : EVM.read 32 bs = EVM.read 32 (bs.take 32) := by
    have echo := front (bs.take 32) (bs.drop 32)
    rwa [List.take_append_drop,List.length_take,Nat.min_eq_left h] at echo
  simp only [EVM.put,nonempty,Bool.false_eq_true,↓reduceIte,EVM.slice,List.take_zero,
    List.length_nil,Nat.sub_zero,List.replicate_zero,List.nil_append]
  rw [headWord _ (by rw [List.length_append]; omega),List.take_append_of_le_length fit,
    List.take_take,Nat.min_eq_left width,← headWord _ full]

theorem copied (p : Process) (e : Exit) (full : 32 ≤ (data e).length) :
    EVM.read 32 (memory p e) = EVM.read 32 (data e) :=
  copiedWord (buffer p) e (n := 32) (Nat.le_refl _) full

theorem mload {bs : Bytes} (ok : a.exit = .returned bs) (full : 32 ≤ bs.length) :
    EVM.read 32 (finish p token r rest a).cpu.memory = EVM.read 32 bs := by
  change EVM.read 32 (memory p a.exit) = _
  rw [ok]
  exact copied _ (.returned bs) full


theorem accepted_iff (p : Process) (token : Address) (r : Request) (rest : List Nat) (a : Outcome) :
    accepted (finish p token r rest a) ↔ Wire.decode .bool a.exit = .value 1 := by
  unfold accepted
  rw [returnData,shape]
  cases e : a.exit with
  | returned bs =>
    simp only [Exit.success,↓reduceIte,List.head?_cons,true_and,data]
    by_cases full : 32 ≤ bs.length
    · have nonempty : bs.isEmpty = false :=
        List.isEmpty_eq_false_iff.mpr (fun bad => by rw [bad] at full; contradiction)
      rw [copied p _ (show 32 ≤ (data (.returned bs)).length from full)]
      by_cases good : EVM.read 32 bs = 1
      · simp [Wire.decode,data,nonempty,full,Nat.not_lt_of_ge full,good,DSL.Ty.fits]
      · simp [Wire.decode,data,nonempty,full,Nat.not_lt_of_ge full,good]
        split <;> simp [good]
    · simp [Wire.decode,full,Nat.lt_of_not_le full]
      split <;> simp
  | _ => simp [Exit.success,Wire.decode]

theorem accepted_reply (p : Process) (token : Address) (r : Request) (rest : List Nat) (a : Outcome) :
    accepted (finish p token r rest a) ↔ reply .bool (finish p token r rest a) = .returned 1 := by
  rw [accepted_iff,response]
  cases Wire.decode .bool a.exit <;> simp [Wire.Decoded.reply]

theorem declined_not_accepted (p : Process) (token : Address) (r : Request) (rest : List Nat) :
    ¬accepted (declined p token r rest) := by
  simp [accepted,declined_cpu]

theorem declined_reply (p : Process) (token : Address) (r : Request) (rest : List Nat) :
    reply .bool (declined p token r rest) = .reverted := rfl

theorem buffer_length (p : Process) : (buffer p).length = 32 * EVM.words p.cpu.memory.length := by
  simp [buffer,EVM.slice]
  omega

theorem Site.memory_length (h : Site p token r rest) (e : Exit) :
    (Transfer.memory p e).length = 32 * EVM.words p.cpu.memory.length := by
  have room := h.room
  have wide : 32 ≤ r.size := by cases r <;> simp [Request.size]
  rw [Transfer.memory,EVM.put]
  split
  · exact buffer_length p
  · simp [EVM.slice,buffer_length,EVM.words]; omega

theorem tail (p : Process) (e : Exit) :
    (memory p e).drop 32 = (buffer p).drop 32 := by
  have fits : ((data e).take 32).length ≤ 32 := by rw [List.length_take]; exact Nat.min_le_left ..
  simp only [memory,EVM.put]
  split
  · rfl
  · simp only [EVM.slice,List.take_zero,List.length_nil,Nat.sub_zero,List.replicate_zero,
      List.nil_append,Nat.zero_add]
    rw [List.drop_append,List.drop_eq_nil_of_le fits,List.nil_append,List.drop_drop,Nat.add_sub_of_le fits]

/-- Exactly the child's committed log suffix, empty on a failed CALL.
    Correct event names and values need a certificate for the callee. -/
def emitted (p : Process) (a : Outcome) : List EVM.Storage.Log :=
  if a.exit.success then a.pending.ledger.state.logs.drop p.journal.ledger.state.logs.length else []

theorem logs (ran : run (entry p token) (child p token r) = some a) (rest : List Nat) :
    (finish p token r rest a).journal.ledger.state.logs =
      p.journal.ledger.state.logs ++ emitted p a := by
  cases ok : a.exit.success with
  | false =>
    rw [rollback ok]
    simp [emitted,ok,Journal.touch]
  | true =>
    have hist : p.journal.ledger.state.logs <+: a.pending.ledger.state.logs := logs_prefix (j := entry p token) ran
    obtain ⟨tail,eq⟩ := hist
    rw [committed ok]
    change a.pending.ledger.state.logs = _
    rw [emitted,ite_eq_left ok,←eq,List.drop_append_length]

end Hence.World.Execution.Transfer
