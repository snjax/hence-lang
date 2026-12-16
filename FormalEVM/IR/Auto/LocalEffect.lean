import FormalEVM.IR.Auto.Effect

namespace FormalEVM.IR.Auto.Coverage.Effect
open EVM World.Execution DSL.Fixed FrameProof
set_option maxHeartbeats 1000000

variable {σ : Type} {encode : σ → List Nat} {a : σ} {j : State} {f : World.Frame}
    {o : Outcome} {d : Endpoint σ} {events : List Event}
    {prog : DSL.Fixed.Flow (DSL.Fixed.Result σ)}

theorem refused {cost : Nat} (run : World.Execution.run j f = some o)
    (h : World.Execution.run j f = WidthGuard.refused j f cost) :
    Effect encode j f prog o := by
  rw [run,WidthGuard.refused] at h
  split at h <;> cases h <;> exact .abort rfl rfl

private theorem denied (run : World.Execution.run j f = some o)
    (h : World.Execution.run j f = some ⟨j,.exception,0,[]⟩) :
    Effect encode j f prog o := by
  rw [run] at h
  cases h
  exact .abort rfl rfl

/-- The same receipt form covers a getter, an arbitrary query, and local
writes with or without an event stream. -/
private theorem localResult {need cost : Nat} {rev : Bool} {data : Bytes} {t : Storage.State}
    (run : World.Execution.run j f = some o) (free : ¬Gate.locked j f.owner)
    (exactRun : World.Execution.run j f =
      some (if f.gas < need then ⟨j,.exception,0,[]⟩
            else ⟨patch j f.owner t,if rev then .reverted data else .returned data,f.gas-cost,[]⟩))
    (bad : rev = true → t = project j f.owner)
    (good : rev = false → ∃ r, prog = .done r ∧ data = payload r.values ∧
        Applied encode (project j f.owner) r.state t) :
    Effect encode j f prog o := by
  rw [run] at exactRun
  by_cases low : f.gas < need
  · rw [ite_eq_left low] at exactRun
    cases exactRun
    exact .abort rfl rfl
  rw [ite_eq_right low] at exactRun
  cases exactRun
  cases rev with
  | true => exact .abort rfl (by simp [bad rfl,patch_project])
  | false =>
    obtain ⟨r,eq,ret,post⟩ := good rfl
    subst prog
    exact .commit [] r rfl (congrArg World.Exit.returned ret)
      (by simpa [Applied,project,patch] using post) (Classical.byContradiction free)

private theorem touched (s : Storage.State) (slots : List Nat) :
    (slots.foldl Storage.State.touch s).current = s.current := by
  induction slots generalizing s with
  | nil => rfl
  | cons _ _ ih => exact ih _

theorem getter
    (run : World.Execution.run j f = some o) (free : ¬Gate.locked j f.owner)
    (initial : Fits encode a (project j f.owner))
    (cert : ∃ cap rev data t, Surface.Agrees d a (Surface.message j f) (World.Pure.input f)
      (project j f.owner) rev data t ∧ Gate.Tariff j f cap rev data t) :
    Effect encode j f (Remote.program d a j f) o := by
  obtain ⟨_,rev,data,t,agree,_,_,_,_,eq⟩ := cert
  apply localResult (rev := rev) (data := data) (t := t) run free (eq f.gas)
  · intro r
    rcases agree with h | ⟨_,_,h,_⟩
    · exact h.2.2.1
    · simp [r] at h
  intro r
  rcases agree with h | ⟨x,k,_,ret,touch,path⟩
  · exact absurd h.1 (by simp [r])
  subst t
  exact ⟨{state := a, values := [x]},path,by simpa [payload] using ret,initial⟩

theorem query {slots : Query.Reads σ}
    (run : World.Execution.run j f = some o) (free : ¬Gate.locked j f.owner)
    (initial : Fits encode a (project j f.owner))
    (cert : Query.Receipt j f (Query.Agrees slots d a (Surface.message j f)
      (World.Pure.input f) (project j f.owner))) :
    Effect encode j f (Remote.program d a j f) o := by
  obtain ⟨cost,rev,data,t,agree,eq⟩ := cert
  apply localResult (need := cost) (cost := cost) (rev := rev) (t := t) (data := data)
    run free (eq f.gas)
  · rintro rfl
    exact agree.2.1
  rintro rfl
  obtain ⟨x,_,ret,rfl,path⟩ := agree
  refine ⟨{state := a, values := [x]},path,by simpa [payload] using ret,?_⟩
  rw [Applied,touched]
  exact initial

theorem emittedAs {ack : Bool}
    (run : World.Execution.run j f = some o) (free : ¬Gate.locked j f.owner)
    (cert : if f.readOnly then World.Execution.run j f = some ⟨j,.exception,0,[]⟩
      else Receipt j f (Eventful.WithAck ack events encode d a (Surface.message j f)
        (World.Pure.input f) (project j f.owner)) ack) :
    Effect encode j f (Remote.program d a j f) o := by
  split at cert
  · exact denied run cert
  obtain ⟨cost,need,rev,t,_,agree,eq⟩ := cert
  apply localResult (need := need) (cost := cost) (rev := rev) (t := t)
    (data := if rev then [] else successBytes ack) run free (by cases rev <;> exact eq f.gas)
  · rintro rfl
    exact agree.1
  rintro rfl
  obtain ⟨b,logs,path,_,_,update⟩ := agree
  exact ⟨{state := b,values := if ack then [1] else [],logs},path,by cases ack <;> rfl,update⟩

theorem emitted
    (run : World.Execution.run j f = some o) (free : ¬Gate.locked j f.owner)
    (cert : if f.readOnly then World.Execution.run j f = some ⟨j,.exception,0,[]⟩
      else Receipt j f (Eventful.Agrees events encode d a (Surface.message j f)
        (World.Pure.input f) (project j f.owner))) :
    Effect encode j f (Remote.program d a j f) o :=
  emittedAs (ack := false) (events := events) (encode := encode) run free cert

theorem write
    (run : World.Execution.run j f = some o) (free : ¬Gate.locked j f.owner)
    (cert : if f.readOnly then World.Execution.run j f = some ⟨j,.exception,0,[]⟩
      else Receipt j f (Agrees encode d a (Surface.message j f)
        (World.Pure.input f) (project j f.owner))) :
    Effect encode j f (Remote.program d a j f) o := by
  apply emitted (events := []) run free
  cases ro : f.readOnly <;> simp only [ro,Bool.false_eq_true,↓reduceIte] at cert ⊢
  rotate_left
  · exact cert
  obtain ⟨cost,need,rev,t,price,agree,eq⟩ := cert
  exact ⟨cost,need,rev,t,price,Eventful.silent agree,eq⟩

end FormalEVM.IR.Auto.Coverage.Effect
