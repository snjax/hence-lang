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

def config (original : Nat → Nat) : Storage.Env :=
  {caller := 20, self := 30, original}

def granted (s : DSL.State) := approveNext s 20 256 limit false

def approval : DSL.Outcome := ⟨.success 1,[.log "Approval" [20,256,limit]]⟩

def Admits (s : DSL.State) :=
  DSL.Examples.Token.admits "approve" {read := s, sender := 20, args := [256,limit]} []
    approval (granted s)

theorem spec {s : DSL.State} (pre : DSL.Examples.Token.Reachable s) :
    Admits s ∧ DSL.Examples.Token.Reachable (granted s) := by
  have ok : Admits s :=
    (DSL.Examples.Token.approve_iff (owner := 20) (spender := 256) (n := limit)
      (isStatic := false) pre.valid.1 (by decide) (by decide) (by decide)).mpr ⟨rfl,rfl⟩
  exact ⟨ok,.call pre ok⟩

abbrev slot := allowanceSlot 20 256

/-- Specialization of the token store to a cold, initially zero allowance. -/
theorem approve (o : Nat → Nat) (st : Storage.State)
    (cold : st.warm slot = false) (fresh : st.current slot = 0) (original : o slot = 0) :
    Storage.run Token.code packet (config o) 30000 st =
      (.done false (write 32 1) 5832,approveAfter (config o) st 256 limit) := by
  let e := config o
  let mem := write 32 limit ++ write 32 (allowanceRoot 20)
  have p := Token.approveBeforeStore decode e st (by change 20 ≠ 0; decide)
    (by rw [args.1]; decide)
  rw [args.1,args.2] at p
  have store := Storage.writeStep (code := Token.code) (i := packet) (s := st) (e := e)
    (pc := 540) (key := slot) (value := limit) (stk := [256]) (mem := mem)
    rfl rfl (by simp)
  have fee : Storage.writePrice st e slot limit = 22100 := by
    change Storage.sstoreCost (st.warm slot) (o slot) (st.current slot) limit = 22100
    rw [cold,original,fresh]; rfl
  rw [fee] at store
  let after := st.store e slot limit
  have topics := Token.Approval.topics packet e after 256 limit (allowanceRoot 20)
  rw [show read 32 (Token.code.drop 543) = approvalTopic by decide +kernel] at topics
  have logs := Storage.join topics (Token.logPath packet e after approvalTopic 20 256 limit _ rfl)
  have path := (p.trans store).trans logs
  have r := Storage.finish path (Token.logHalt packet e _ _) 30000
  exact r

theorem records {o : Nat → Nat} {k : Token.Scope} {s : DSL.State} {st : Storage.State}
    (layout : Client.Layout k) (rep : Token.Represents k st s) :
    let after := approveAfter (config o) st 256 limit
    Token.Represents k after (granted s) ∧
    Token.Trace (config o) st approval.trace after.logs := by
  refine ⟨fun c member => ?_,.event (name := "Approval") (a := 20) (b := 256)
    (n := limit) (by decide +kernel)⟩
  exact (rep _ member).approve (config o) limit (layout.apart c member)

end FormalEVM.Flash.Grant
