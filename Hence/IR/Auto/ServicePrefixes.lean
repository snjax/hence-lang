import Hence.IR.Auto.Batch.JournalProbe
import Hence.IR.Auto.ServiceAdmits
import Hence.IR.Auto.ServiceRootInputs

/-! Lift any admission-based history theorem to all finite request lists.
    The residual request is identified at the actual ledger after the prefix.
    An EVM revert, exceptional halt or discarded write still counts as a run. -/

namespace Hence.IR.Auto.ServiceReplay.ServiceRoots
open World World.Execution Proof Batch
attribute [local irreducible] World.Execution.run

def inPlan (ds : List Bundle.Item) (i : Request) : Bool :=
  i.frame.codeAt == i.frame.owner && (Bundle.sites ds).contains i.frame.owner

def inspect (ds : List Bundle.Item) (j : State) (xs : List Request) :=
  JournalReplay.inspect j (xs.takeWhile (inPlan ds))

def Blocked (ds : List Bundle.Item) (k : State) (i : Request) : Prop :=
  inPlan ds i = false ∨ ¬ i.payable k ∨
    World.Execution.run (i.credit k) i.frame = none ∧
      ∃ z g, Coverage.Descendant (i.credit k) i.frame z g ∧ Calls.precompile g.codeAt = true

def Prefixes (ds : List Bundle.Item) (j : State) (claim : List Request → Prop) : Prop :=
  ∀ xs, let (qs,k) := inspect ds j xs
    driveJournal j (xs.take qs.length) = some (qs,k) ∧
    claim (xs.take qs.length) ∧
    ∀ i, xs[qs.length]? = some i → Blocked ds k i

theorem prefixes {ds : List Bundle.Item} {j : State} {claim : List Request → Prop}
    (installed : Bundle.Installed ds j)
    (linked : ∀ d ∈ ds, ServiceNetwork d ds j Coverage.Ordinary)
    (check : ∀ xs, Admits ds (fun _ _ => True) Coverage.Ordinary j xs → claim xs) :
    Prefixes ds j claim := by
  intro xs
  generalize seen : inspect ds j xs = pair
  obtain ⟨qs,k⟩ := pair
  obtain ⟨past,rest,joined,ran,stop⟩ := JournalReplay.inspect.sound seen
  have count : qs.length = past.length := by
    simpa only [List.length_map] using congrArg List.length (journalOrder ran)
  have eq : xs = past ++ (rest ++ xs.dropWhile (inPlan ds)) :=
    (show xs.takeWhile (inPlan ds) ++ xs.dropWhile (inPlan ds) = xs from
      List.takeWhile_append_dropWhile).symm.trans (by rw [joined,List.append_assoc])
  have ok : (past ++ rest).all (inPlan ds) = true := joined ▸ List.all_takeWhile
  have fit := Admits.of_run (net := ds) ran (fun i m => by
    simpa only [inPlan,Bool.and_eq_true,beq_iff_eq,List.contains_iff_mem] using
      List.all_eq_true.mp ok i (List.mem_append_left rest m))
  have take : xs.take qs.length = past := by rw [eq,count,List.take_left]
  dsimp only
  rw [take]
  refine ⟨ran,check past fit,?_⟩
  intro i next
  rw [eq,count,List.getElem?_append_right (Nat.le_refl _),Nat.sub_self] at next
  cases rest with
  | nil =>
    have outside := List.head?_dropWhile_not (inPlan ds) xs
    simp only [List.nil_append,← List.head?_eq_getElem?] at next
    rw [next] at outside
    exact .inl outside
  | cons a tail =>
    have same : a = i := Option.some.inj next
    subst i
    have target := List.all_eq_true.mp ok a (List.mem_append_right past List.mem_cons_self)
    simp only [inPlan,Bool.and_eq_true,beq_iff_eq,List.contains_iff_mem] at target
    obtain ⟨d,m,own⟩ := List.mem_map.mp target.2
    by_cases paid : a.payable k
    · have stuck := stop a tail rfl paid
      refine .inr (.inr ⟨stuck,?_⟩)
      obtain ⟨_,_,played,_,same,_⟩ := certify installed linked (fun _ h => h) _ past fit
      cases Option.some.inj (played.symm.trans ran)
      apply Classical.byContradiction
      intro absent
      have ordinary : Coverage.Ordinary (a.credit k) a.frame :=
        fun {_ _} path => Bool.eq_false_iff.mpr fun pre => absent ⟨_,_,path,pre⟩
      obtain ⟨_,done⟩ := Coverage.network_total
        ((linked d m).cover ((a.images k).trans same) (target.1.trans own.symm) ordinary)
      rw [stuck] at done
      contradiction
    · exact .inr (.inl paid)

end Hence.IR.Auto.ServiceReplay.ServiceRoots
