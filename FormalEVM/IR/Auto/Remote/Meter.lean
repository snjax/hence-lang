import FormalEVM.IR.Auto.Remote.Schedule
import FormalEVM.IR.Auto.Remote.Terminal

/-! Terminal prices at the start of a reply, a lock release, or a denial. -/
namespace FormalEVM.IR.Auto.FrameProof.Remote
open EVM World World.Execution DSL.Fixed
set_option maxHeartbeats 800000

variable {σ : Type} {j : State} {f : World.Frame} {held : Bool} {Q : Postcondition σ}
  {pc v : Nat} {xs ws : List Nat} {t : Storage.State} {res : Result σ}
  {prog : DSL.Fixed.Flow (Result σ)}

theorem Point.billRevert {p : Process} (pt : Point j f held pc xs ws t p) (init : State)
    (h : Gate.Deny (j.ledger.code f.codeAt) pc) (lim : xs.length ≤ 1022) :
    payment init p = debit init p.observations 5 5
    (fun gas => some ⟨init,.reverted [],gas,p.observations⟩) := by
  funext gas
  have k := pt.fund gas
  have path : EVM.Path (image (Remote.fund p gas)) (Pure.input (Remote.fund p gas).env) (Remote.fund p gas).cpu 0
      ⟨pc,xs,payload ws⟩ := by rw [k.cpu]; exact .refl _
  rw [←k.code] at h
  exact h.eval path lim init

theorem pricedRevert (h : Gate.Deny (j.ledger.code f.codeAt) pc)
    (lim : xs.length ≤ 1022) (denied : prog = .fail) : Priced j f held Q pc xs ws t prog := by
  subst prog
  intro p pt stage
  refine ⟨At.revert h lim rfl p pt stage,?_⟩
  rw [pt.billRevert j h lim]
  exact .denied (Nat.le_refl _)

theorem pricedReply (op : ((j.ledger.code f.codeAt)[pc]?.getD 0).toNat = 0xf3)
    (value : Q res t (EVM.write 32 v)) :
    Priced j f false Q pc (0::32::xs) (v::ws) t (.done res) := by
  intro p h stage
  refine ⟨At.reply op value p h stage,?_⟩
  have eq : payment j p = debit j p.observations 0 0
      (fun gas => some ⟨p.journal,.returned (EVM.write 32 v),gas,p.observations⟩) := by
    rw [debit.zero]
    funext gas
    exact halt (halt_pure ((h.fund gas).replyStep op) (Nat.zero_le _)) j
  rw [eq]
  exact .returned (Nat.le_refl _) value

theorem Point.billDone {raw : EVM.Bytes} {p : Process} (h : Point j f true pc xs ws t p) (init : State)
    (ready : Ready j f true) (release : Gate.Release (j.ledger.code f.codeAt) pc)
    (op : Ending (j.ledger.code f.codeAt) pc xs ws raw) (width : xs.length ≤ 1022) :
    payment init p = debit init p.observations 104 104
    (fun gas => some ⟨(Gate.release p).journal,.returned raw,gas,p.observations⟩) := by
  funext gas
  have k := h.fund gas
  have ok : Gate.Release (image (Remote.fund p gas)) (Remote.fund p gas).cpu.pc := by
    rw [k.code,k.cpu]; exact release
  have path := ok.path_rw (p:=Remote.fund p gas) (by rw [k.cpu]; exact width)
    (by rw [k.env]; exact ready.writable rfl)
  simp only [payment,debit]
  split
  · exact path.low (by assumption) _
  · rw [path.paid (Nat.le_of_not_lt (by assumption))]
    exact halt (halt_pure (k.releaseStep op) (Nat.zero_le _)) init

theorem pricedDone (ready : Ready j f true)
    (release : Gate.Release (j.ledger.code f.codeAt) pc)
    (op : ((j.ledger.code f.codeAt)[pc+3]?.getD 0).toNat = 0)
    (width : xs.length ≤ 1022) (value : Q res t []) :
    Priced j f true Q pc xs ws t (.done res) := by
  intro p h stage
  refine ⟨At.done ready release op width value p h stage,?_⟩
  rw [h.billDone j ready release (.stop op) width]
  exact .returned (Nat.le_refl _) value

end FormalEVM.IR.Auto.FrameProof.Remote
