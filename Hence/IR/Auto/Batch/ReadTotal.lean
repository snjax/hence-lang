import Hence.IR.Auto.Batch.ReadBudgets
import Hence.DSL.Fixed.StrictReads

/-! Total read forecasts for selected methods with a strict source and a
provider covering its policy. The envelope depends on inputs alone, even at
zero gas. The result feeds ReadForecast.replay without assuming a forecast
or an execution result. -/
namespace Hence.IR.Auto.Batch.Timed.Calls.ReadForecast
open World.Execution DSL.Fixed FrameProof JournalReplay.Participants

variable {σ : Type} {P : Request → Prop} {Q : Path σ}

/-- A provider only has to handle admitted requests inside the policy.
It may return either a value or a certified refusal. -/
def Reader.Supports (reader : Reader Q) (P : Request → Prop) :=
  ∀ q, P q → q.method.accepts q.args = true → ∀ v : q.method.view = true,
    ∃ a, reader.read q v = some a

theorem follow_total {reader : Reader Q} {prog : Flow (Result σ)}
    (safe : prog.StrictReads P) (supports : reader.Supports P) :
    ∃ t, follow reader (strict prog) = some t := by
  induction prog with
  | done _ | fail => exact ⟨_,rfl⟩
  | reason => exact False.elim safe
  | call q resume ih =>
    obtain ⟨allowed,viewing,valid,halt,next⟩ := safe
    obtain ⟨ans,read⟩ := supports q allowed valid viewing
    have flow : strict (.call q resume) = .call q (fun a => strict (resume a)) := by
      rw [strict,ite_eq_left (show stops (resume .reverted) = true by rw [halt]; rfl)]
    rw [flow,follow]
    simp only [valid,guard,viewing,↓reduceDIte,↓reduceIte,
      Option.pure_def,Option.bind_eq_bind,Option.bind_some,read]
    cases ans with
    | refused => exact ⟨_,rfl⟩
    | word n _ =>
      obtain ⟨tail,run⟩ := ih _ (next n)
      simp only [run,Option.bind_some]
      exact ⟨_,rfl⟩

variable {owner : World.Address} {k : State} {s : σ} {d : Endpoint σ}
  {ds : List (Endpoint σ)} {ids : List Nat}
  {i : ServiceReplay.Request} {paths : ServiceReplay.Request → Path σ}
  {encode : σ → List Nat} {events : List Event} {rt : EVM.Bytes}
  {router : Bucket.Plan} {groups : List (Coverage.Group σ)}

/-- Use selector uniqueness for the entire certified ABI. Even if the picked
list repeats or permutes indices, the index used by allGas resolves to d. -/
theorem selected {tag : Nat}
    (complete : Coverage.Complete rt router encode events ds groups)
    (mem : d ∈ pick ds ids) (hit : tag = FixedEntry.tag d.header) :
    ∃ idx, (pick ds ids).findIdx? (fun e => tag == FixedEntry.tag e.header) = some idx ∧
      (pick ds ids)[idx]? = some d := by
  cases found : (pick ds ids).findIdx? (fun e => tag == FixedEntry.tag e.header) with
  | none =>
    have miss := (List.findIdx?_eq_none_iff.mp found) d mem
    simp [hit] at miss
  | some idx =>
    obtain ⟨lt,matchTag,_⟩ := List.findIdx?_eq_some_iff_getElem.mp found
    refine ⟨idx,rfl,List.getElem?_eq_some_iff.mpr ⟨lt,?_⟩⟩
    exact complete.unique (pick_subset ds (List.getElem_mem lt)) (pick_subset ds mem)
      ((eq_of_beq matchTag).symm.trans hit)

/-- Entry-level rule for policies specialized to a single source state
or request. It makes no demands on unselected methods. -/
theorem allGas_of_program (reader : ∀ i, Reader (paths i))
    (complete : Coverage.Complete rt router encode events ds groups)
    (mem : d ∈ pick ds ids) (admitted : NextResolved.envelope owner k d i 0)
    (safe : (Remote.program d s (i.credit k) i.frame).StrictReads P)
    (supports : (reader i).Supports P) :
    ∃ r, allGas reader owner k s ds ids i = some r := by
  obtain ⟨idx,found,row⟩ := selected complete mem admitted.2.2.2.2.1
  obtain ⟨t,ran⟩ := follow_total safe supports
  refine ⟨t.out,?_⟩
  unfold allGas
  exact Option.bind_eq_some_iff.mpr ⟨idx,found,Option.bind_eq_some_iff.mpr ⟨d,row,
    Option.filter_eq_some_iff.mpr ⟨Option.map_eq_some_iff.mpr ⟨t,ran,rfl⟩,decide_eq_true admitted⟩⟩⟩

/-- Apply a reusable method certificate to the concrete ABI arguments and
addresses of the selected frame. -/
theorem allGas_total {policy : σ → Context → Request → Prop}
    (reader : ∀ i, Reader (paths i))
    (complete : Coverage.Complete rt router encode events ds groups)
    (mem : d ∈ pick ds ids) (admitted : NextResolved.envelope owner k d i 0)
    (safe : Endpoint.StrictReads policy d)
    (supports : (reader i).Supports (policy s (Surface.message (i.credit k) i.frame))) :
    ∃ r, allGas reader owner k s ds ids i = some r :=
  allGas_of_program reader complete mem admitted
    (safe s (Surface.message _ _) i.frame.sender.isLt i.frame.owner.isLt _) supports

end Hence.IR.Auto.Batch.Timed.Calls.ReadForecast
