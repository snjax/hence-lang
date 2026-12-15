import FormalEVM.IR.Auto.ServiceDecoder

/-! Match a secondary route table to the same source endpoint and header as
    the dispatcher. A CheckedPath from its body determines when control reaches
    a continuation. The continuation sees the actual process after the gate,
    dispatch and decoding costs, including the selected argument stack. -/
namespace FormalEVM.IR.Auto.ServiceReplay
open DSL.Service EVM World.Execution

variable {raw : List Nat} {deps : Imports} {code : Bytes} {q : Bucket.Plan}
  {ts : Targets} {receiver : Nat} {hs : List Header} {p : Program}
  {body pc reject : Nat} {stack : List Nat} {ok : Prop}

theorem translated (src : Translation raw deps p) : parse raw deps = .ok p := by
  have eq := src.decoded
  cases h : parse raw deps <;> simp [h, Except.toOption] at eq
  rw [eq]

private theorem sameHeader {a b : Header} (unique : (hs.map Header.name).Nodup)
    (ha : a ∈ hs) (hb : b ∈ hs) (eq : a.name = b.name) : a = b := by
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp ha
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hb
  have ii : i < (hs.map Header.name).length := by simpa
  have jj : j < (hs.map Header.name).length := by simpa
  have : i = j := (unique.getElem_inj (hi := ii) (hj := jj)).mp (by simpa)
  subst j
  rfl

theorem Admission.checked (a : Admission raw deps code q ts receiver hs)
    (src : Translation raw deps p) {e : Endpoint} (entry : e ∈ p.endpoints)
    (recorded : hs.any (fun h => h.name == e.name && h.body == body && h.before.isNone) = true)
    (d : Snapshot) (hit : Region.sig d.input = ServiceRoute.tag e)
    (path : CheckedPath code d ⟨body,[],[]⟩ ok pc (GatedBucket.rejectPC q) stack) :
    ∃ h ∈ hs, h.matchesSource p ts e = true ∧ h.before = none ∧
      CheckedPath code d ⟨5,[],[]⟩ (h.accepts d = true ∧ ok) pc (GatedBucket.rejectPC q) stack := by
  have names := a.matched
  unfold headers at names
  rw [translated src] at names
  have unique := (of_decide_eq_true (Bool.and_eq_true_iff.mp names).1).2
  obtain ⟨g,mg,good⟩ := List.any_eq_true.mp recorded
  simp only [Bool.and_eq_true,beq_iff_eq,Option.isNone_iff_eq_none] at good
  obtain ⟨h,mh,bound,steps⟩ := a.enter src entry d hit
  have key := (of_decide_eq_true (Bool.and_eq_true_iff.mp bound).1).1
  have eq : h = g := sameHeader unique mh mg (key.trans good.1.1.symm)
  subst g
  refine ⟨h,mh,bound,good.2,CheckedPath.step steps ?_⟩
  by_cases pay : h.accepts d = true
  · simpa only [pay,ite_true,true_and,good.1.2] using path
  · simp [pay,CheckedPath]
    exact Reach.done (stack := []) (by decide)

open FormalEVM.World hiding Bytes
open scoped Classical
variable {j : State} {f : World.Frame}

/-- A busy gate refuses even malformed calldata before the selector is read. -/
theorem Admission.blocked (a : Admission raw deps code q ts receiver hs)
    (img : j.ledger.code f.codeAt = code) (native : World.Calls.precompile f.codeAt = false)
    (busy : Gate.locked j f.owner) : World.Execution.run j f = some (Gate.refusal j f.gas) := by
  subst code
  exact (GatedBucket.installed a.router.checked).run_locked native busy

def atEntry (j : State) (f : World.Frame) (gas pc : Nat) (stack : List Nat) : Process :=
  next (Gate.opened (start j f)) gas ⟨pc,stack,[]⟩ j

/-- A denied call includes its REVERT cost in the threshold. An admitted
    call pays the lock check (115) and the measured prefix before entering k. -/
noncomputable def Entered (j : State) (f : World.Frame) (ok : Prop)
    (k : Nat → Option World.Execution.Outcome) : Prop :=
  ∃ gas, World.Execution.run j f =
    if ok then
      if Gate.locked j f.owner then some (Gate.refusal j f.gas)
      else if f.gas < 115 + gas then some ⟨j,.exception,0,[]⟩
      else k gas
    else if f.gas < gas then some ⟨j,.exception,0,[]⟩
      else some ⟨j,.reverted [],f.gas-gas,[]⟩

theorem CheckedPath.enter
    (path : CheckedPath code (snapshot (start j f)) ⟨5,[],[]⟩ ok pc reject stack)
    (gate : Gate.Installed code reject)
    (img : j.ledger.code f.codeAt = code) (native : World.Calls.precompile f.codeAt = false)
    (k : Nat → Option World.Execution.Outcome) (follow : ∀ g, eval j (atEntry j f g pc stack) = k g) :
    Entered j f ok k := by
  subst code
  unfold CheckedPath at path
  unfold Entered
  split at path
  next pass =>
    obtain ⟨g,steps⟩ := path
    refine ⟨g,?_⟩
    rw [ite_eq_left pass]
    split
    next busy => exact gate.run_locked native busy
    next free =>
      have pre := Gate.Check.opened (p := start j f) gate.gate
        (by change (0:Nat) ≤ 1022; decide) (by simpa [Gate.locked, start] using free)
      have trace := pre.trans (steps (Gate.opened (start j f)) rfl rfl rfl)
      rw [World.Execution.run,native]
      simp only [Bool.false_eq_true,↓reduceIte]
      split
      · exact trace.low (by assumption) j
      next paid =>
        refine Eq.trans (trace.paid (Nat.le_of_not_lt paid) j) ?_
        exact follow g
  next refused =>
    simp only [ite_eq_right refused]
    exact path.reverted gate rfl native

end FormalEVM.IR.Auto.ServiceReplay
