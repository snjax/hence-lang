import FormalEVM.Flash.Creation

namespace FormalEVM.Flash.Grant
open EVM
open Token (approvalTopic allowanceSlot allowanceRoot logged approveAfter)
open DSL.Examples.Token (approveNext)
set_option maxRecDepth 16000
set_option maxHeartbeats 750000
attribute [local irreducible] Token.allowanceSlot Token.allowanceRoot

def limit : Nat := 31

def memory := scratch [0x095ea7b3,256,limit]

def packet : Input := ⟨slice memory 28 68,0⟩

theorem decode : Token.Decodes .approve packet := by
  refine ⟨⟨rfl,by decide +kernel,?_⟩,by decide +kernel⟩
  rw [← (Token.binding .approve).1]
  decide +kernel

theorem args : Token.arg packet 4 = 256 ∧ Token.arg packet 36 = limit := by decide +kernel

variable (a : World.Address)

def config (original : Nat → Nat) : Storage.Env :=
  {caller := a.val, self := 30, original}

def granted (s : DSL.State) := approveNext s a.val 256 limit false

def approval : DSL.Outcome := ⟨.success 1,[.log "Approval" [a.val,256,limit]]⟩

def Admits (s : DSL.State) :=
  DSL.Examples.Token.admits "approve" {read := s, sender := a.val, args := [256,limit]} []
    (approval a) (granted a s)

theorem spec (nz : a.val ≠ 0) {s : DSL.State} (pre : DSL.Examples.Token.Reachable s) :
    Admits a s ∧ DSL.Examples.Token.Reachable (granted a s) := by
  have ok : Admits a s :=
    (DSL.Examples.Token.approve_iff (owner := a.val) (spender := 256) (n := limit)
      (isStatic := false) pre.valid.1 a.isLt (by decide) (by decide)).mpr
      ⟨by rw [DSL.Examples.Token.approvePlan,ite_eq_right nz];rfl,rfl⟩
  exact ⟨ok,.call pre ok⟩

abbrev slot := allowanceSlot a.val 256

/-- Specialization of the token store to a cold, initially zero allowance. -/
theorem approve (nz : a.val ≠ 0) (o : Nat → Nat) (st : Storage.State)
    (cold : st.warm (slot a) = false) (fresh : st.current (slot a) = 0) (original : o (slot a) = 0) :
    Storage.run Token.code packet (config a o) 30000 st =
      (.done false (write 32 1) 5832,approveAfter (config a o) st 256 limit) := by
  let e := config a o
  let mem := write 32 limit ++ write 32 (allowanceRoot a.val)
  have p := Token.approveBeforeStore decode e st nz
    (by rw [args.1]; decide)
  rw [args.1,args.2] at p
  have store := Storage.writeStep (code := Token.code) (i := packet) (s := st) (e := e)
    (pc := 540) (key := slot a) (value := limit) (stk := [256]) (mem := mem)
    rfl rfl (by simp)
  have fee : Storage.writePrice st e (slot a) limit = 22100 := by
    change Storage.sstoreCost (st.warm (slot a)) (o (slot a)) (st.current (slot a)) limit = 22100
    rw [cold,original,fresh]; rfl
  rw [fee] at store
  let after := st.store e (slot a) limit
  have topics := Token.Approval.topics packet e after 256 limit (allowanceRoot a.val)
  rw [show read 32 (Token.code.drop 543) = approvalTopic by decide +kernel] at topics
  have logs := Storage.join topics (Token.logPath packet e after approvalTopic a.val 256 limit _ rfl)
  have path := (p.trans store).trans logs
  have r := Storage.finish path (Token.logHalt packet e _ _) 30000
  exact r

theorem records (nz : a.val ≠ 0) {o : Nat → Nat} {k : Token.Scope} {s : DSL.State} {st : Storage.State}
    (apart : Token.Apart k (.allowance a.val 256)) (rep : Token.Represents k st s) :
    let after := approveAfter (config a o) st 256 limit
    Token.Represents k after (granted a s) ∧
    Token.Trace (config a o) st (approval a).trace after.logs := by
  refine ⟨fun c member => ?_,.event (name := "Approval") (a := a.val) (b := 256)
    (n := limit) (by decide +kernel)⟩
  rw [granted,approveNext,ite_eq_left ⟨nz,by decide,rfl⟩]
  exact (rep _ member).approve (config a o) limit (apart c member)

end FormalEVM.Flash.Grant
