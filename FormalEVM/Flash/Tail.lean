import FormalEVM.World.WriteSet
import FormalEVM.Flash.Guard
import FormalEVM.World.Gate
import FormalEVM.IR.Region.Suffix
import FormalEVM.World.TailLoop

namespace FormalEVM.Flash
open World World.Execution World.Calls
set_option maxRecDepth 28000
set_option maxHeartbeats 8000000

def TailIndependent (runtime : EVM.Bytes) : Prop :=
  ∀ {j : State} {f : Frame} {m : Method}, j.ledger.code f.codeAt = runtime →
    Decodes m (Pure.input f) → ∀ bs : Bytes, run j f = run j {f with data := f.data ++ bs}

def width (m : Method) := 4 + 32 * (signature m).inputs.length
def cut (m : Method) := if m = .loan then 177 else (body m).pc

/-- All lender writes are confined to the fee word, including callbacks
    from arbitrary foreign programs. The loop cut follows relocation. -/
theorem confined : WriteSet.Confined code [0] :=
  WriteSet.sound (plan := ⟨[0],[cut .loan],450⟩) (by decide +kernel)

theorem checkedBodies (m : Method) :
    EVM.TailCheck.cyclic code (width m) (cut m) 450 (body m).pc [] = true ∧
    EVM.TailCheck.cyclic code (width m) (cut m) 450 (cut m) [] = true := by
  cases m <;> decide +kernel

variable {j : State} {f : Frame} {m : Method} {g : Nat} {b : EVM.Frame}

private theorem linear (installed : j.ledger.code f.codeAt = code)
    (path : EVM.Storage.Plain code (Pure.input f) (context j f) ⟨2,[phaseWord j f],[]⟩
        (project j f.owner) g b (project j f.owner)) :
    Execution.Gate.Linear (start j f) (102+g) (next (loaded j f) g b j) := by
  let q := next (start j f) 2 ⟨1,[0],[]⟩ j
  have a : Execution.Gate.Linear (start j f) 2 q :=
    .step (step_pure (by rw [show image (start j f) = code from installed]; rfl))
      (by decide) (by decide)
  have b : Execution.Gate.Linear q 100 (next q 100 ⟨2,[phaseWord j f],[]⟩ j) := by
    have h := step_tload (p := q) (k := 0) (stack := [])
      (by rw [opcode,show image q = code from installed]; rfl) rfl
    exact .step h (by decide) (by simp)
  have init : Execution.Gate.Linear (start j f) 102 (loaded j f) := by
    simpa only [next,q,loaded,start,Nat.sub_sub] using a.trans b
  apply init.trans
  rw [←installed] at path
  have x := Straight.unchanged (p := loaded j f) path
  refine ⟨?_,x.low,x.gas,x.seen⟩
  intro paid entry
  simpa only [applyStorage,patch_project,next,loaded] using eval_storage (p := loaded j f) path paid entry

private def deniedCost (lock : Nat) := if lock = 0 then 16+28+33+45+5 else 16+55+5

open EVM.Storage in
private theorem denied {i : EVM.Input} {lock : Nat} {e : EVM.Storage.Env}
    (dec : Decodes m i) (no : ¬ Gate lock e.caller m) (s : EVM.Storage.State) :
    Plain code i e ⟨2,[lock],[]⟩ s (deniedCost lock) ⟨75,[0,0],[]⟩ s := by
  have a := Entry.phase i e s lock
  by_cases idle : lock = 0
  · subst lock
    cases m <;> try exact (no rfl).elim
    obtain ⟨val,len,sel⟩ := (repay_iff _).mp dec
    have b := matchIdle i e s
    have c := matchRoute i e s
    have d := matchLoan i e s
    have diff : id .fees ≠ EVM.read 4 i.data := by rw [←sel]; decide
    have neq : id .loan ≠ EVM.read 4 i.data := by rw [←sel]; decide
    rw [ite_eq_left ⟨val,show 4 ≤ i.data.length by omega⟩] at b
    rw [ite_eq_right diff] at c
    rw [ite_eq_right (fun ok => neq ok.2.2)] at d
    exact join (join (join (join a b) c) d) (Entry.deny i e s)
  · rw [deniedCost,ite_eq_right idle]
    rw [ite_eq_right idle] at a
    have b := matchActive lock i e s
    rw [ite_eq_right (fun yes => by
      have eq := unique dec ((repay_iff _).mpr ⟨yes.2.2.1,yes.2.1,yes.1⟩)
      subst m
      exact no ⟨idle,yes.2.2.2⟩)] at b
    exact join (join a b) (Entry.deny i e s)

private theorem extend {i : EVM.Input} (d : Decodes m i) (bs : Bytes) :
    Decodes m {i with data := i.data ++ bs} := by
  have four : 4 ≤ i.data.length := Nat.le_trans (Nat.le_add_right _ _) d.2.1
  have sel := IR.Region.readAppend bs four
  cases m with
  | fees => simp only [fees_iff,List.length_append,sel] at *; exact ⟨d.1,by omega,d.2.2⟩
  | repay => simp only [repay_iff,List.length_append,sel] at *; exact ⟨d.1,by omega,d.2.2⟩
  | loan =>
    rw [loan_iff] at d ⊢
    have fit : 32 ≤ (i.data.drop 4).length := by rw [List.length_drop]; omega
    simp only [List.length_append,sel,arg,List.drop_append_of_le_length four,
      IR.Region.readAppend bs fit]
    exact ⟨d.1,by omega,d.2.2⟩

/-- Equal execution results also cover a closed gate, a static writer,
    insufficient gas and every iteration of the external-call loop. -/
theorem tails : TailIndependent code := by
  intro j f m installed d bs
  let h := {f with data := f.data ++ bs}
  have dh : Decodes m (Pure.input h) := extend d bs
  have pair (c : Nat) (b : EVM.Frame) (k : Nat)
      (pass : EVM.TailCheck.cyclic code (width m) k 450 b.pc [] = true)
      (again : EVM.TailCheck.cyclic code (width m) k 450 k [] = true)
      (a : Execution.Gate.Linear (start j f) (102+c) (next (loaded j f) c b j))
      (a' : Execution.Gate.Linear (start j h) (102+c) (next (loaded j h) c b j)) :
      run j f = run j h := by
    unfold run
    rw [show h.codeAt = f.codeAt by rfl]
    split
    · rfl
    change eval j (start j f) = eval j (start j h)
    by_cases paid : 102+c ≤ f.gas
    · rw [a.paid paid,a'.paid paid]
      rw [←installed] at pass again
      exact Tail.loop (p := next (loaded j f) c b j) j bs (size := width m) (cut := k)
        (fuel := 450) pass again d.2.1
    · rw [a.low (Nat.lt_of_not_ge paid),a'.low (Nat.lt_of_not_ge paid)]
      rfl
  by_cases gate : Gate (phaseWord j f) f.sender.val m
  · exact pair (cost m) (body m) (cut m) (checkedBodies m).1 (checkedBodies m).2
      (linear installed (matched (m := m) ⟨d,gate⟩ _))
      (linear (f := h) installed (matched (m := m) ⟨dh,gate⟩ _))
  · have stop : EVM.TailCheck.cyclic code (width m) 75 450 75 [] = true := by
      cases m <;> decide +kernel
    exact pair _ ⟨75,[0,0],[]⟩ 75 stop stop
      (linear installed (denied d gate _))
      (linear (f := h) installed (denied dh gate _))

end FormalEVM.Flash
