import FormalEVM.IR.Auto.Progress

namespace TestProgress
open FormalEVM IR.Auto IR.Auto.Coverage DSL.Fixed World.Execution

-- A reordered collection covering every kind of evidence and a missing row.
def modes : List (Group Unit) :=
  [⟨[5],.remote (fun _ => True)⟩, ⟨[2],.write⟩, ⟨[4],.narrow⟩,
   ⟨[3],.emit (fun _ => True)⟩, ⟨[0],.getter []⟩,
   ⟨[1],.query (fun _ => True) (fun _ _ => [])⟩, ⟨[6],.sequence (fun _ => True)⟩]

example : (List.range 8).map (fun i => eligible modes i false) =
    [true,true,true,true,true,false,false,false] := by decide
example : (List.range 8).map (fun i => eligible modes i true) =
    [true,true,false,false,false,false,false,false] := by decide
example : eligible (⟨[5],.getter []⟩::modes) 5 false = false := by decide

abbrev Program := Flow (Result Unit)
def success : Program := .done {state := (), values := [1]}
def request : Request := ⟨400,⟨"value",[],[.scalar .uint],true⟩,[]⟩
variable (j : State) (f : World.Frame)

-- A dispatched revert must have a replayable denial. Rollback alone
-- used to suffice, even when no branch in the source could fail.
example : Step [] (fun _ : Unit => []) j () f ⟨j,.reverted [],9,[]⟩ () := .abort rfl rfl
example : Settlement (.fail : Program) ⟨j,.reverted [],9,[]⟩ := .rejected [] none rfl rfl
example : ¬ Settlement success ⟨j,.reverted [],9,[]⟩ := by
  intro h
  obtain ⟨tr,reason,path,_⟩ := h.revertPath rfl
  cases tr <;> simp [success,Flow.replay] at path

example : ¬ Settlement (.fail : Program) ⟨j,.reverted [1],9,[]⟩ := by
  intro h
  obtain ⟨tr,reason,path,raw⟩ := h.revertPath rfl
  cases tr <;> simp [Flow.replay] at path
  subst reason
  contradiction

example : ¬ Settlement (.reason "no" : Program) ⟨j,.reverted [],9,[]⟩ := by
  intro h
  obtain ⟨tr,reason,path,raw⟩ := h.revertPath rfl
  cases tr <;> simp [Flow.replay] at path
  subst reason
  contradiction

example : ¬ Settlement success ⟨j,.exception,1,[]⟩ := by
  intro h
  cases h <;> contradiction

-- Even with a child call, every reply can leave the parent successful.
example : ¬ Settlement (.call request (fun _ => success)) ⟨j,.reverted [],9,[]⟩ := by
  intro h
  obtain ⟨tr,reason,path,_⟩ := h.revertPath rfl
  cases tr with
  | nil => contradiction
  | cons pair tail =>
    cases pair
    cases tail <;> simp [success,Flow.replay] at path <;> split at path <;> contradiction

def denied : Program := .call request (fun reply =>
    match reply with
    | .returned _ => success
    | _ => .reason "no")
example : Settlement denied ⟨j,.reverted (failureBytes (some "no")),7,[]⟩ :=
  .rejected [(request,.malformed)] (some "no") (by simp [denied,Flow.replay]) rfl
example : denied.replay [(request,.returned [1])] ≠ some (.revert (some "no")) := by
  simp [denied,success,Flow.replay]

-- Exact thresholds cannot be changed, even while preserving the price.
example (h : Charge j f j (.reverted []) 22 23) :
    ¬ Charge j f j (.reverted []) 22 24 := by
  intro other
  exact (by decide : 23 ≠ 24) (h.unique other (by simp)).2

-- Execute PUSH0 PUSH0 REVERT at and immediately below its actual threshold.
def journal : State := { ledger := {state := {}, code := fun _ => [0x5f,0x5f,0xfd]} }
def frame : World.Frame := ⟨200,200,100,0,[],4,false⟩
example : run journal {frame with gas := 3} = some ⟨journal,.exception,0,[]⟩ := by rfl
example : run journal frame = some ⟨journal,.reverted [],0,[]⟩ := by rfl
example : ¬ Charge journal frame journal (.returned []) 4 4 := by
  intro h
  have atCost := h.2 4
  have actual : run journal {frame with gas := 4} = some ⟨journal,.reverted [],0,[]⟩ := by rfl
  rw [actual, ite_eq_right (Nat.lt_irrefl 4)] at atCost
  cases atCost

end TestProgress
