import Hence.Market.Network
import Hence.Market.Histories
import Hence.IR.Auto.ServicePrefixes

/-! Forecast inherited local calls from the supplied sources and the audited
    state after any executable prefix. The next call is not interpreted by
    the EVM probe. Its role and gas bound come from the checked image. -/
namespace Hence.Market.Replay
open World World.Execution Proof IR IR.Auto IR.Auto.ServiceReplay DSL.Exchange.Full
set_option maxRecDepth 24000
set_option maxHeartbeats 750000
attribute [local irreducible] run project

def Role.inherited : Role → Bool
  | .getter _ | .update _ => true
  | _ => false

local instance (p : DSL.Service.Program) (i : EVM.Input) : Decidable (ServiceReplay.denied p i) := by
  unfold ServiceReplay.denied
  cases (IR.ServiceRoute.route p i).1 <;> infer_instance

/-- A sufficient check. An approval key must already belong to the
    collision-checked footprint of this pool. -/
def localEntry (p : DSL.Service.Program) (frames : List Frame) (owner : Address) (k : State)
    (i : Request) (role : Option Role) (cap : Nat) : Bool :=
  let f := i.frame
  let j := i.credit k
  f.codeAt == owner && f.owner == owner && decide (i.payable k) &&
    j.ledger.state.transient f.owner 0 == 0 && admitsFrame frames j f &&
    !decide (ServiceReplay.denied p (Pure.input f)) &&
    role.any Role.inherited && decide (cap ≤ f.gas)

/-- Neither role nor gas threshold is supplied by the caller. -/
def Witness.localCheck (w : Witness) (raw : List Nat) (body : EVM.Bytes)
    (p : DSL.Service.Program) (frames : List Frame) (owner : Address) (k : State) (i : Request) : Bool :=
  let role := w.selected i.frame
  localEntry p frames owner k i role (w.roleBudget raw body role)

/-- Exact ABI exit on the checked domain. Typed failures have no local
    receipt rule here and cannot satisfy the forecast. -/
def predictLocal (p : DSL.Service.Program) (s : DSL.State) (j : State) (f : Frame) : Option Exit := do
  let key := IR.ServiceRoute.route p (Pure.input f)
  let c := ServiceReplay.frameArgs (snapshot (start j f)) f.readOnly s key.2
  let plan ← p.execute key.1 (Exchange.ambient j f) c []
  match plan.result with
    | .success words => some (.returned (words.flatMap (EVM.write 32)))
    | .failure .empty => some (.reverted [])
    | .failure .staticViolation => some .exception
    | .failure (.typed ..) => none

private theorem LocalOutcomes.forecast {p live j f s m cap} (h : LocalOutcomes p live j f s m cap) :
    ∃ o, run j f = some o ∧ predictLocal p s j f = some o.exit ∧ o.observed = [] := by
  obtain ⟨out,t,model,receipt⟩ := h
  obtain ⟨_,_,_,_,_,_,plan,done,result,_⟩ := (model [] _ t).mpr ⟨rfl,rfl,rfl⟩
  have eq := congrArg DSL.Service.Outcome.result result.symm
  change plan.result = _ at eq
  simp only [predictLocal,done,bind,Option.bind]
  rw [eq]
  rw [LocalExit] at receipt
  split at receipt
  · rename_i n success
    obtain ⟨_,_,ran,_⟩ := receipt
    refine ⟨_,ran,?_,rfl⟩
    simp [DSL.Service.liftOutcome,success,Exchange.output]
    split <;> simp
  · rename_i failed
    obtain ⟨_,_,_,ran⟩ := receipt
    refine ⟨_,ran,?_,rfl⟩
    simp [DSL.Service.liftOutcome,failed]
  · rename_i failed
    obtain ⟨_,_,ran⟩ := receipt
    refine ⟨_,ran,?_,rfl⟩
    simp [DSL.Service.liftOutcome,failed]
  · contradiction

def LocalForecast (w : Witness) (raw : List Nat) (body : EVM.Bytes) (p : DSL.Service.Program)
    (frames : List Frame) (owner : Address) (k : State) (s : DSL.State) :=
  ∀ i, w.localCheck raw body p frames owner k i = true →
    ∃ o, driveJournal k [i] = some ([i.record k o],i.settle k o) ∧
      predictLocal p s (i.credit k) i.frame = some o.exit ∧ o.observed = []

theorem Checked.localForecast {raw boot body base total w p frames owner k s}
    (h : Checked raw boot body base total w)
    (src : DSL.Service.Translation raw imports p) (sep : LP.Separate (scopeOf frames))
    (img : k.ledger.code owner = body) (native : Calls.precompile owner = false)
    (state : StateAt p (scopeOf frames) (project k owner) s) :
    LocalForecast w raw body p frames owner k s := by
  intro i pass
  simp only [Witness.localCheck,localEntry,Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true',decide_eq_false_iff_not,
    decide_eq_true_eq] at pass
  obtain ⟨⟨⟨⟨⟨⟨⟨site,own⟩,paid⟩,free⟩,fits⟩,allowed⟩,localRole⟩,gas⟩ := pass
  have fit := admitsFrame.sound fits
  have st : StateAt p (scopeOf frames) (project (i.credit k) i.frame.owner) s :=
    state.same (by simp only [project,i.slots,own])
  have image : (i.credit k).ledger.code i.frame.codeAt = body := by rw [i.images,site,img]
  have ordinary : Calls.precompile i.frame.codeAt = false := by rw [site,native]
  have gate : ¬ Gate.locked (i.credit k) i.frame.owner := not_not_intro free
  suffices step : ∃ o, run (i.credit k) i.frame = some o ∧
      predictLocal p s (i.credit k) i.frame = some o.exit ∧ o.observed = [] from by
    obtain ⟨o,ran,matched⟩ := step
    exact ⟨o,by simp [driveJournal,paid,ran],matched⟩
  rcases h.selected src allowed with ⟨_,row⟩ | ⟨r,mem,c,row⟩
  · rw [row] at localRole
    contradiction
  rw [row] at localRole gas
  cases r with
  | getter m =>
    have mbr := Witness.member mem
    exact (h.getterOutcomes src mbr c allowed image ordinary gate fit.1 st.represented st.valid st.clean
      (fit.2 _ (h.decodeGetter src allowed mbr c)) gas).forecast
  | update m =>
    have mbr := Witness.member mem
    exact (h.updateOutcomes src mbr c allowed image ordinary gate fit.1 st.represented st.valid st.clean
      (fit.2 _ (h.decodeUpdate src allowed mbr c)) sep gas).forecast
  | _ => contradiction

/-- A single audited state per root must predict all eligible next inputs,
    including inputs that revert, fail static checks or are discarded. -/
def LocalAfterPrefixes (lp exchange actions : List Nat) (boot body : EVM.Bytes) (base total : Nat)
    (roots plan : List Bundle.Item) (j : State) : Prop :=
  ∀ xs, let (qs,k) := ServiceRoots.inspect plan j xs
    poolKeys roots qs = true → ∀ d ∈ roots,
    let frames := ServiceRoots.Checks.footprint d.target qs
    let live := scopeOf frames
    ∃ raw w p calls s, Sources lp exchange actions raw ∧ Checked raw boot body base total w ∧
      DSL.Service.Translation actions (dependencies lp exchange) p ∧ p.valid = true ∧
      ServiceRoots.Projection.Extracts d.target qs calls ∧
      ServiceReplay.Audit p (StateAt p live) (Applied raw w p live) DSL.empty calls s ∧
      StateAt p live (project k d.target) s ∧ LocalForecast w raw body p frames d.target k s

theorem localAfterPrefixes {lp exchange actions boot body base total roots plan creator tokens j}
    (linked : ∀ d ∈ plan, ServiceNetwork d plan j Coverage.Ordinary) (subset : roots ⊆ plan)
    (images : ∀ d ∈ roots, d.image = body)
    (prefixes : ServiceRoots.Prefixes plan j
      (Results (networkSpec lp exchange actions boot body base total).result roots plan creator tokens j)) :
    LocalAfterPrefixes lp exchange actions boot body base total roots plan j := by
  intro xs
  have h := prefixes xs
  generalize ServiceRoots.inspect plan j xs = pair at h ⊢
  obtain ⟨qs,k⟩ := pair
  obtain ⟨played,results,_⟩ := h
  obtain ⟨qs',k',ran,_,_,_,_,model,_⟩ := results
  cases Option.some.inj (played.symm.trans ran)
  intro keys d mem
  rw [ite_eq_left keys] at model
  obtain ⟨calls,last,extract,_,⟨raw,w,p,sources,checked,src,valid,audited⟩,slots⟩ := model.history d mem
  obtain ⟨s,proof,st⟩ := audited.history
  have state := st.same (b := project k d.target) (by rw [project]; exact slots)
  have img := (model.observed.1 d (subset mem)).trans (images d mem)
  exact ⟨raw,w,p,calls,s,sources,checked,src,valid,extract,proof,state,
    checked.localForecast (sources.translation.mp src) (keysOk.sound (List.all_eq_true.mp keys d mem))
      img (linked d (subset mem)).native state⟩

theorem withLocalForecast {lp exchange actions boot body base total roots plan creator tokens j}
    (installed : Bundle.Installed plan j)
    (linked : ∀ d ∈ plan, ServiceNetwork d plan j Coverage.Ordinary) (subset : roots ⊆ plan)
    (images : ∀ d ∈ roots, d.image = body)
    (h : Universal (networkSpec lp exchange actions boot body base total).result roots plan creator tokens j ∧
      Funded (networkSpec lp exchange actions boot body base total).result roots plan creator tokens j) :
    Universal (networkSpec lp exchange actions boot body base total).result roots plan creator tokens j ∧
    Funded (networkSpec lp exchange actions boot body base total).result roots plan creator tokens j ∧
    CheckedInputs (networkSpec lp exchange actions boot body base total).result roots plan creator tokens j ∧
    ServiceRoots.Prefixes plan j
      (Results (networkSpec lp exchange actions boot body base total).result roots plan creator tokens j) ∧
    LocalAfterPrefixes lp exchange actions boot body base total roots plan j := by
  have ps := ServiceRoots.prefixes installed linked h.2
  exact ⟨h.1,h.2,h.2.checkedInputs installed linked,ps,localAfterPrefixes linked subset images ps⟩

end Hence.Market.Replay
