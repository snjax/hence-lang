import FormalEVM.Flash.GrantBoot
import FormalEVM.World.Wire

namespace FormalEVM.Flash.Allowance
open Grant (slot config)
open EVM
open Token (approvalTopic allowanceSlot allowanceRoot logged approveAfter)
open DSL.Examples.Token (approveNext)
set_option maxRecDepth 16000
set_option maxHeartbeats 750000
attribute [local irreducible] Token.allowanceSlot Token.allowanceRoot

variable (n : Nat)

/-- Exact calldata for the single approval issued during creation. -/
def memory := scratch [0x095ea7b3,256,n]

def packet : Input := ⟨write 4 0x095ea7b3 ++ write 32 256 ++ write 32 n,0⟩

theorem spender : Token.arg (packet n) 4 = 256 := by
  unfold Token.arg
  rw [show (packet n).data.drop 4 = write 32 256 ++ write 32 n by rfl]
  exact World.Wire.read_word 256 (by decide) _

theorem decode : Token.Decodes .approve (packet n) := by
  refine ⟨⟨rfl,by change 68 ≤ 68;decide,?_⟩,(Token.clean _ _).mp ?_⟩
  · have prefix_read (front tail : Bytes) :
        read front.length (front ++ tail) = read front.length front := by
      induction front with
      | nil => rfl
      | cons _ _ ih => simp [EVM.read,ih]
    have selector := prefix_read (write 4 0x095ea7b3) (write 32 256 ++ write 32 n)
    rw [write_length] at selector
    rw [← (Token.binding .approve).1,Token.sig,packet]
    simp only [List.append_assoc, selector]
    decide +kernel
  · change Token.arg (packet n) 4 >>> 160 = 0
    rw [spender n]
    decide

theorem args (word : n < modulus) : Token.arg (packet n) 4 = 256 ∧ Token.arg (packet n) 36 = n := by
  refine ⟨spender n,?_⟩
  unfold Token.arg
  rw [show (packet n).data.drop 36 = write 32 n by rfl,read_write]
  exact Nat.mod_eq_of_lt word

variable (a : World.Address)

def granted (s : DSL.State) := approveNext s a.val 256 n false

def approval : DSL.Outcome := ⟨.success 1,[.log "Approval" [a.val,256,n]]⟩

def Admits (s : DSL.State) :=
  DSL.Examples.Token.admits "approve" {read := s, sender := a.val, args := [256,n]} []
    (approval n a) (granted n a s)

theorem spec (word : n < modulus) (nz : a.val ≠ 0) {s : DSL.State} (pre : DSL.Examples.Token.Reachable s) :
    Admits n a s ∧ DSL.Examples.Token.Reachable (granted n a s) := by
  have ok : Admits n a s :=
    (DSL.Examples.Token.approve_iff (owner := a.val) (spender := 256) (n := n)
      (isStatic := false) pre.valid.1 a.isLt (by decide) word).mpr
      ⟨by rw [DSL.Examples.Token.approvePlan,ite_eq_right nz];rfl,rfl⟩
  exact ⟨ok,.call pre ok⟩

/-- SSTORE of zero into a fresh cell pays the cold surcharge and a no-op. -/
def replyGas := if n = 0 then 25732 else 5832

theorem replyGas_bound : 5832 ≤ replyGas n ∧ replyGas n ≤ 30000 := by
  unfold replyGas
  split <;> decide

/-- Specialization of the token store to a cold, initially zero allowance. -/
theorem approve (word : n < modulus) (nz : a.val ≠ 0) (o : Nat → Nat) (st : Storage.State)
    (cold : st.warm (slot a) = false) (fresh : st.current (slot a) = 0) (original : o (slot a) = 0) :
    Storage.run Token.code (packet n) (config a o) 30000 st =
      (.done false (write 32 1) (replyGas n),approveAfter (config a o) st 256 n) := by
  let e := config a o
  let mem := write 32 n ++ write 32 (allowanceRoot a.val)
  have p := Token.approveBeforeStore (decode n) e st nz
    (by rw [(args n word).1]; decide)
  rw [(args n word).1,(args n word).2] at p
  have store := Storage.writeStep (code := Token.code) (i := packet n) (s := st) (e := e)
    (pc := 540) (key := slot a) (value := n) (stk := [256]) (mem := mem)
    rfl rfl (by simp)
  have fee : Storage.writePrice st e (slot a) n = (if n = 0 then 2200 else 22100) := by
    change Storage.sstoreCost (st.warm (slot a)) (o (slot a)) (st.current (slot a)) n = (if n = 0 then 2200 else 22100)
    rw [cold,original,fresh]
    by_cases z : n = 0 <;> simp [Storage.sstoreCost,z]
  rw [fee] at store
  let after := st.store e (slot a) n
  have topics := Token.Approval.topics (packet n) e after 256 n (allowanceRoot a.val)
  rw [show read 32 (Token.code.drop 543) = approvalTopic by decide +kernel] at topics
  have logs := Storage.join topics (Token.logPath (packet n) e after approvalTopic a.val 256 n _ rfl)
  have path := (p.trans store).trans logs
  have r := Storage.finish path (Token.logHalt (packet n) e _ _) 30000
  unfold replyGas
  by_cases z : n = 0
  · rw [ite_eq_left z] at r ⊢; exact r
  · rw [ite_eq_right z] at r ⊢; exact r

theorem records (nz : a.val ≠ 0) {o : Nat → Nat} {k : Token.Scope} {s : DSL.State} {st : Storage.State}
    (apart : Token.Apart k (.allowance a.val 256)) (rep : Token.Represents k st s) :
    let after := approveAfter (config a o) st 256 n
    Token.Represents k after (granted n a s) ∧
    Token.Trace (config a o) st (approval n a).trace after.logs := by
  refine ⟨fun c member => ?_,.event (name := "Approval") (a := a.val) (b := 256)
    (n := n) (by decide +kernel)⟩
  rw [granted,approveNext,ite_eq_left ⟨nz,by decide,rfl⟩]
  exact (rep _ member).approve (config a o) n (apart c member)

end FormalEVM.Flash.Allowance
