import FormalEVM.IR.Auto.ServiceVisits

/-! Admission of arbitrary finite inputs without supplied outcomes. A closed
    literal-address graph needs no execution for free calls. For dynamic
    targets, only earlier requests require the whole resulting ledger. -/
namespace FormalEVM.IR.Auto.ServiceReplay.ServiceRoots
open World World.Execution Proof
attribute [local irreducible] run drive

/-- The last request can stop once there are no more dynamic destinations.
    Use the execution's own bound, so there is no user-specified cutoff. -/
def probe (ds : List Bundle.Item) (j : State) : List Request → Bool
  | [] => true
  | i :: rest =>
    if i.payable j ∧ i.frame.owner ∈ Bundle.sites ds ∧ i.frame.codeAt = i.frame.owner then
      if rest.isEmpty then Coverage.Probe.checks (i.frame.gas + 1) (i.credit j) i.frame
      else
        match run (i.credit j) i.frame with
        | none => false
        | some o => probe ds (i.settle j o) rest
    else false

def fixedTargets (ds : List Bundle.Item) (xs : List Request) : Bool :=
  xs.all (fun i => i.frame.value == 0 && i.fee.isNone &&
    (Bundle.sites ds).contains i.frame.owner && i.frame.codeAt == i.frame.owner) &&
    Bundle.Closed ds

def admission (ds : List Bundle.Item) (j : State) (xs : List Request) : Bool :=
  fixedTargets ds xs || probe ds j xs

def Decides (ds : List Bundle.Item) (j : State) : Prop :=
  ∀ xs, admission ds j xs = true ↔ Admits ds (fun _ _ => True) Coverage.Ordinary j xs

variable {ds : List Bundle.Item} {j k : State} {xs : List Request}

theorem fixedTargets.sound (installed : Bundle.Installed ds j)
    (pass : fixedTargets ds xs = true) :
    Admits ds (fun _ _ => True) Coverage.Ordinary j xs := by
  simp only [fixedTargets,Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem,
    beq_iff_eq,Option.isNone_iff_eq_none] at pass
  obtain ⟨ok,closed⟩ := pass
  induction xs generalizing j with
  | nil => trivial
  | cons i rest ih =>
    obtain ⟨⟨⟨zero,fee⟩,member⟩,direct⟩ := ok i (.head _)
    refine ⟨Request.free.payable ⟨zero,fee⟩ _,member,direct,trivial,?_,
      fun _ ran => ih (installed.of_code (Request.installed ran)) (fun _ m => ok _ (.tail _ m))⟩
    suffices net : Coverage.Network (i.credit j) i.frame from fun _ _ node => (net node).2
    apply Coverage.Direct.network closed
    · intro e mem
      obtain ⟨d,h,rfl⟩ := List.mem_map.mp mem
      exact installed.of_code (i.images j) d h
    · rw [direct]
      simpa [Bundle.images,Bundle.sites,Function.comp_def] using member

private theorem checked {u : State} {f : Frame} {o : Outcome} (ran : run u f = some o) :
    Coverage.Probe.checks (f.gas + 1) u f = true := by
  unfold run at ran
  split at ran
  · contradiction
  next h => exact Coverage.Probe.of_drive (Bool.eq_false_iff.mpr h) ran

theorem probe.iff (linked : ∀ d ∈ ds, ServiceNetwork d ds j Coverage.Ordinary)
    (same : k.ledger.code = j.ledger.code) :
    probe ds k xs = true ↔ Admits ds (fun _ _ => True) Coverage.Ordinary k xs := by
  induction xs generalizing k with
  | nil => simp [probe,Admits]
  | cons i rest ih =>
    rw [probe,Admits]
    split
    next ok =>
      obtain ⟨paid,member,direct⟩ := ok
      constructor
      · intro pass
        by_cases empty : rest = []
        · subst rest
          obtain ⟨o,ran⟩ := Coverage.Probe.total (by simpa only [List.isEmpty_nil,ite_true] using pass :
            Coverage.Probe.checks (i.frame.gas + 1) (i.credit k) i.frame = true)
          exact ⟨paid,member,direct,trivial,ordinaryOfRun ran,fun _ _ => trivial⟩
        · rw [ite_eq_right (mt List.isEmpty_iff.mp empty)] at pass
          split at pass
          · contradiction
          next o ran =>
            refine ⟨paid,member,direct,trivial,ordinaryOfRun ran,?_⟩
            intro a eq
            cases Option.some.inj (ran.symm.trans eq)
            exact (ih ((Request.installed ran).trans same)).mp pass
      · rintro ⟨_,_,_,_,ordinary,tail⟩
        obtain ⟨d,mem,own⟩ := List.mem_map.mp member
        obtain ⟨o,ran⟩ := Coverage.network_total
          ((linked d mem).cover ((i.images k).trans same) (direct.trans own.symm) ordinary)
        split
        · exact checked ran
        · rw [ran]
          exact (ih ((Request.installed ran).trans same)).mpr (tail _ ran)
    next bad =>
      exact ⟨by simp,fun h => absurd ⟨h.1,h.2.1,h.2.2.1⟩ bad⟩

theorem decideAdmission (installed : Bundle.Installed ds j)
    (linked : ∀ d ∈ ds, ServiceNetwork d ds j Coverage.Ordinary) :
    Decides ds j := by
  intro xs
  rw [admission,Bool.or_eq_true,probe.iff linked rfl]
  exact ⟨fun h => h.elim (fixedTargets.sound installed) id, Or.inr⟩

end FormalEVM.IR.Auto.ServiceReplay.ServiceRoots
