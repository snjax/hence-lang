import FormalEVM.IR.Auto.FrameLink

/-! A read-only World continuation. Unlike Storage.step this also models
TIMESTAMP. There is no transient write, so STATICCALL needs no special case. -/
namespace FormalEVM.IR.Auto.FrameProof.Query
open EVM World.Execution

set_option maxHeartbeats 1500000

def charge (j : State) (f : World.Frame) (cost : Nat) (r : Bool)
    (data : Bytes) (u : Storage.State) (gas : Nat) : Option Outcome :=
  some (if gas < cost then ⟨j,.exception,0,[]⟩
    else ⟨patch j f.owner u, if r then .reverted data else .returned data,gas-cost,[]⟩)

def From (j : State) (f : World.Frame) (a : EVM.Frame) (t : Storage.State) (Q : WP.Post) :=
  ∃ cost r data u, Q r data u ∧ ∀ gas,
    eval j (proc f a (patch j f.owner t) gas) = charge j f cost r data u gas

variable {j : State} {f : World.Frame} {t u : Storage.State} {pc g : Nat}
    {xs : List Nat} {a b : EVM.Frame} {Q : WP.Post}

theorem From.prepend (tail : From j f b u Q)
    (path : ∀ gas, Gate.Linear (proc f a (patch j f.owner t) gas) g
      (proc f b (patch j f.owner u) (gas-g))) : From j f a t Q := by
  obtain ⟨cost,r,data,x,h,done⟩ := tail
  refine ⟨g+cost,r,data,x,h,?_⟩
  intro gas
  by_cases low : gas < g
  · rw [(path gas).low low,charge,ite_eq_left (by omega)]; rfl
  rw [(path gas).paid (by exact Nat.le_of_not_gt low),done,charge,charge,Nat.sub_sub]
  simp only [show gas-g < cost ↔ gas < g+cost by omega]

theorem From.pure (tail : From j f b t Q)
    (path : EVM.Path (j.ledger.code f.codeAt) (World.Pure.input f) a g b) : From j f a t Q :=
  tail.prepend (g := g) (fun _ => Gate.Linear.pure path)

theorem From.localOp (tail : From j f b u Q)
    (op : Storage.step (j.ledger.code f.codeAt) (World.Pure.input f) (context j f) a t =
      .next g 0 b u)
    (pos : 0 < g) (width : b.stack.length ≤ 1024) : From j f a t Q := by
  apply tail.prepend (g := g)
  intro gas
  have h := Gate.Linear.step (p := proc f a (patch j f.owner t) gas)
    (step_local (project_patch j f.owner t) op) pos width
  change Gate.Linear _ _ (proc f b (patch (patch j f.owner t) f.owner u) (gas-g)) at h
  rw [patch_patch] at h
  exact h

theorem From.clock (op : ((j.ledger.code f.codeAt)[pc]?.getD 0).toNat = 66)
    (room : xs.length < 1024)
    (tail : From j f ⟨pc+1,j.ledger.state.timestamp.val::xs,[]⟩ t Q) :
    From j f ⟨pc,xs,[]⟩ t Q :=
  tail.prepend (g := 2) (fun _ =>
    Gate.Linear.step (step_timestamp op) (by decide) (Nat.succ_le_iff.mpr room))

theorem deny (h : Gate.Deny (j.ledger.code f.codeAt) pc)
    (limit : xs.length ≤ 1022) (refusal : Q true [] (project j f.owner)) :
    From j f ⟨pc,xs,[]⟩ t Q := by
  apply From.pure _ (h.path (World.Pure.input f) xs [] limit)
  refine ⟨0,true,[],project j f.owner,refusal,?_⟩
  intro gas
  rw [charge,patch_project]
  have op : EVM.step (j.ledger.code f.codeAt) (World.Pure.input f)
      ⟨pc+3,0::0::xs,[]⟩ = .halt 0 true [] := by
    simp only [EVM.step,h.revert]
    rfl
  exact halt (halt_pure (p := proc f ⟨pc+3,0::0::xs,[]⟩ (patch j f.owner t) gas)
    op (Nat.zero_le _)) j

private theorem answerWith {x endPC fee : Nat}
    (a : ((j.ledger.code f.codeAt)[pc]?.getD 0).toNat = 95)
    (b : ((j.ledger.code f.codeAt)[pc+1]?.getD 0).toNat = 82)
    (g : ((j.ledger.code f.codeAt)[endPC]?.getD 0).toNat = 243)
    (last : Path (j.ledger.code f.codeAt) (World.Pure.input f)
      ⟨pc+2,[],write 32 x⟩ fee ⟨endPC,[0,32],write 32 x⟩)
    (accept : Q false (write 32 x) t) : From j f ⟨pc,[x],[]⟩ t Q := by
  apply From.pure (b := ⟨pc+1,[0,x],[]⟩) (g := 2) _
    (Path.cons (g := 2) (by simp only [EVM.step,a]) (by simp) (.refl _))
  have shape : put [] 0 (write 32 x) = write 32 x := by simp [put,slice]
  apply From.localOp (b := ⟨pc+2,[],write 32 x⟩) (g := 6) (u := t) _
    (Storage.mstore b (n := 0) rfl rfl shape) (by decide) (by simp)
  apply From.pure _ last
  refine ⟨0,false,write 32 x,t,accept,?_⟩
  intro gas
  have op : EVM.step (j.ledger.code f.codeAt) (World.Pure.input f)
      ⟨endPC,[0,32],write 32 x⟩ = .halt 0 false (write 32 x) := by
    simp only [EVM.step,g]
    change EVM.Action.halt (expand (write 32 x) 0 32) false (write 32 x) = _
    simp [expand,memCost,words]
  exact halt (halt_pure (p := proc f ⟨endPC,[0,32],write 32 x⟩ (patch j f.owner t) gas)
    op (Nat.zero_le _)) j

theorem answer {x : Nat} (ok : wordReturn (j.ledger.code f.codeAt) pc = true)
    (accept : Q false (write 32 x) t) : From j f ⟨pc,[x],[]⟩ t Q := by
  simp only [wordReturn,Region.sees,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨a,b,⟨d,v⟩,f0,g,_⟩ := ok
  refine answerWith (endPC := pc+5) (fee := 5) a b g ?_ accept
  refine Path.first (Proof.Steps.push1 d v) (by simp) ?_
  refine .cons (g := 2) ?_ (by simp) (.refl _)
  simp only [EVM.step,f0]

def shortReply (c : Bytes) (pc : Nat) :=
  Region.sees c pc [.op 95,.op 82,.op 89,.op 95,.op 243]

/-- At a local getter exit the only memory word is the returned value. -/
theorem answerSized {x : Nat} (ok : Query.shortReply (j.ledger.code f.codeAt) pc = true)
    (accept : Q false (write 32 x) t) : From j f ⟨pc,[x],[]⟩ t Q := by
  simp only [Query.shortReply,Region.sees,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨a,b,d,f0,g,_⟩ := ok
  refine answerWith (endPC := pc+4) (fee := 4) a b g ?_ accept
  refine Path.first (g := 2) (b := ⟨pc+3,[32],write 32 x⟩) ?_ (by simp) ?_
  · simp only [EVM.step,d]
    simp [words]
  refine .cons (g := 2) ?_ (by simp) (.refl _)
  simp only [EVM.step,f0]

end FormalEVM.IR.Auto.FrameProof.Query
