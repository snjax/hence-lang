import Hence.Core.Theory.Conserved
import Hence.Core.Theory.Lives

/-!
**What the report about a gain rests on.** `Life.clear` says for the token of a gain: if `gaps` finds nothing in the source, `gain` can read
every request of the history that goes to this token. This covers what others do while the contract waits for an answer. Tables that no method
writes keep what the constructor has put there, so what an invariant said of them then is true at every moment.
-/
namespace Hence.Core.Spec
variable {p : Core.Spec} {me now : Nat} {s₀ : State}

/-- No method writes the table. -/
def Fixed (p : Core.Spec) (T : String) : Prop := ∀ m ∈ p.methods ++ p.receive.toList, m.body.spares T = true

/-- What no method writes is as in the state `s₀`. -/
def AsFirst (p : Core.Spec) (s₀ s : State) : Prop := ∀ T, Fixed p T → Same T s₀ s

theorem enter_leaves {T : String} (fixed : Fixed p T) (s : State) (c : Ctx) (i : Input) : (p.enter s c i).Leaves T s := by
  have each {m : Method} (mem : m ∈ p.methods ++ p.receive.toList) (args : List Nat) : (m.flow p false s c args).Leaves T s := Method.same (fixed m mem) s args
  unfold Core.Spec.enter; split
  · trivial
  · split
    · next e => exact each (by simp [e]) _
    · trivial
  · split
    · next e => exact each (List.mem_append_left _ (List.mem_of_find?_eq_some e)) _
    · trivial

/-- An entry is a flow of `enter`, or it fails. -/
private theorem entry_or (d : Doors) (s : State) (c : Ctx) (i : Input) : (∃ j, entry p d s c i = p.enter s c j) ∨ entry p d s c i = .fail .empty := by
  cases d with
  | none => exact .inl ⟨i,rfl⟩
  | some ms => cases i with
    | method sig args =>
      by_cases k : (p.methods.find? (·.canonical == sig)).any (ms.contains ·.name) = true
      · exact .inl ⟨.method sig args,ite_eq_left k⟩
      · exact .inr (ite_eq_right k)
    | _ => exact .inr rfl

/-- Where the requests of an entry come from, in a history that began with `s₀`. -/
def Entered.FromSource (p : Core.Spec) (s₀ : State) (e : Entered) : Prop := ∀ x ∈ e.acts, x.request.From (AsFirst p s₀) (asks p) (pays p)

theorem Succeeds.from_source {f : Flow} {acts : List Act} {xs : List Entered} {r : Outcome} (h : Succeeds p me now f acts xs r) :
    ∀ s, (∀ T, Fixed p T → f.Leaves T s) → f.Every (AsFirst p s₀) (Request.From (AsFirst p s₀) (asks p) (pays p)) → AsFirst p s₀ s →
      AsFirst p s₀ r.state ∧ (∀ x ∈ acts, x.request.From (AsFirst p s₀) (asks p) (pays p)) ∧ ∀ e ∈ xs, e.FromSource p s₀ := by
  induction h using Succeeds.rec (motive_1 := fun _ _ s xs t _ => AsFirst p s₀ s → AsFirst p s₀ t ∧ ∀ e ∈ xs, e.FromSource p s₀) with
  | none => rename_i first; exact ⟨first,fun _ m => absurd m List.not_mem_nil⟩
  | call c i _ _ _ _ goes _ ih ih' =>
    rename_i acts r xs _ _ _ _ _ _ first
    have ⟨after,acts,inside⟩ : AsFirst p s₀ r.state ∧ (∀ x ∈ acts, x.request.From (AsFirst p s₀) (asks p) (pays p)) ∧ ∀ e ∈ xs, e.FromSource p s₀ := by
      rcases entry_or (p := p) _ _ c i with ⟨j,e⟩ | e
      · exact ih _ (fun T k => by rw [e]; exact enter_leaves k _ c j) (by rw [e]; exact enter_every first) first
      · rw [e] at goes; cases goes
    have ⟨last,rest⟩ := ih' after
    refine ⟨last,fun e m => ?_⟩
    rcases List.mem_append.mp m with m | m
    · exact inside e m
    · rcases List.mem_cons.mp m with rfl | m
      · exact acts
      · exact rest e m
  | done r => intro s leaves _ first; exact ⟨fun T k => (first T k).trans (leaves T k),fun _ m => absurd m List.not_mem_nil,fun _ m => absurd m List.not_mem_nil⟩
  | shut t a _ ih =>
    intro s leaves every first
    have ⟨last,acts,inside⟩ := ih s (fun T k => leaves T k t a) (every.2 t a nofun) first
    exact ⟨last,fun x m => (List.mem_cons.mp m).elim (fun e => e ▸ every.1) (acts x),inside⟩
  | window a _ _ ih ih' =>
    rename_i t _ _
    intro s leaves every first
    have ⟨back,during⟩ := ih fun T k => (first T k).trans (leaves T k).1
    have ⟨last,acts,inside⟩ := ih' _ (fun T k => (leaves T k).2 _ a) (every.2 _ a fun _ => back) back
    exact ⟨last,fun x m => (List.mem_cons.mp m).elim (fun e => e ▸ every.1) (acts x),fun e m => (List.mem_append.mp m).elim (during e) (inside e)⟩

theorem Run.from_source {s t : State} {cs : List Call} (h : Run p me s cs t) (first : AsFirst p s₀ s) :
    AsFirst p s₀ t ∧ ∀ e ∈ cs.flatMap Call.all, e.FromSource p s₀ := by
  induction h with
  | nil => exact ⟨first,fun _ m => absurd m List.not_mem_nil⟩
  | cons fits _ ih =>
    have ⟨after,acts,inside⟩ := fits.goes.from_source _ (fun T k => enter_leaves k _ _ _) (enter_every first) first
    have ⟨last,rest⟩ := ih after
    refine ⟨last,fun e m => ?_⟩
    rcases List.mem_append.mp (by simpa only [List.flatMap_cons] using m) with m | m
    · rcases List.mem_append.mp m with m | m
      · exact inside e m
      · cases List.mem_singleton.mp m; exact acts
    · exact rest e m

theorem Life.from_source (h : Life p) : AsFirst p h.first.state h.state ∧ ∀ e ∈ h.entries, e.FromSource p h.first.state := by
  simpa [Life.entries] using h.run.from_source (s₀ := h.first.state) fun _ _ _ => rfl

theorem entriesDiffer_sound {f g : String × List Nat} (d : entriesDiffer p f g = true) (valid : Valid p s₀) :
    Fixed p f.1 ∧ Fixed p g.1 ∧ s₀ f.1 f.2 ≠ s₀ g.1 g.2 := by
  simp only [entriesDiffer,Bool.and_eq_true,List.any_eq_true,List.all_eq_true] at d
  obtain ⟨⟨r,mem,d⟩,both⟩ := d
  refine ⟨fun m k => (both m k).1,fun m k => (both m k).2,?_⟩
  have holds := valid.2 r mem
  split at d
  next cond e =>
    rw [e] at holds
    exact Expr.differs_sound d holds Nat.one_ne_zero
  next => cases d

/-- **Where `gaps` finds nothing, `gain` can read every request to the token.** `token` is a field with the keys `ks`, and `t` is the address that
    it holds, now and at the start. The one premise is that nobody answers at the address 0. -/
theorem Life.clear [Model p] (h : Life p) {token : String} {ats : List (List Nat)} (none_ : gaps p token ats = []) {ks : List Nat} (which : ks ∈ ats) {t : Address}
    (at_ : h.state token ks = t ∨ h.first.state token ks = t) (zero : ∀ e ∈ h.entries, ∀ x ∈ e.acts, x.request.to ≠ some Spec.ether) :
    ∀ e ∈ h.entries, ∀ x ∈ e.acts, x.request.Clear t := by
  intro e m x k
  have ⟨last,all⟩ := h.from_source
  have valid : Valid p h.first.state := h.birth.1
  have fixed : Fixed p token := fun b k => Body.gaps_spares (gaps_body none_ k)
  have at_ : h.first.state token ks = t := at_.elim (fun e => (last token fixed ks).symm.trans e) id
  by_cases ether : t = Spec.ether
  · exact .inl ⟨ether,zero e m x k⟩
  refine .inr ⟨ether,fun to => ?_⟩
  have from_ := all e m x k
  revert from_ to
  cases x.request with
  | create | send => exact fun _ _ => trivial
  | call a v sig args trust =>
    intro to ⟨b,m,e,⟨s,same,there⟩,_⟩
    subst e
    show b.sig.counted = true
    cases k : b.sig.counted with
    | true => rfl
    | false =>
      have far := uncounted_of_gaps none_ b (List.mem_filter.mpr ⟨m,by simp only [k,Bool.not_false]⟩)
      unfold Ask.elsewhere farFrom at far
      split at far
      next g e =>
        simp only [Bool.and_eq_true,List.all_eq_true] at far
        have ⟨_,rest,ne⟩ := entriesDiffer_sound (far.2 ks which) valid
        have here : a = s g.1 g.2 := there g.1 g.2 (Expr.entry_eq e)
        exact absurd (at_.trans ((Option.some.inj to).symm.trans (here.trans (same _ rest _)))) ne
      next => cases far

/-- The same for a token that no field gives. Then `gaps` names every call that `gain` cannot read. -/
theorem Life.clear_any (h : Life p) (none_ : gaps p "" [] = []) (t : Address) (zero : ∀ e ∈ h.entries, ∀ x ∈ e.acts, x.request.to ≠ some Spec.ether) :
    ∀ e ∈ h.entries, ∀ x ∈ e.acts, x.request.Clear t := by
  intro e m x k
  by_cases ether : t = Spec.ether
  · exact .inl ⟨ether,zero e m x k⟩
  refine .inr ⟨ether,fun _ => ?_⟩
  have from_ := h.from_source.2 e m x k
  revert from_
  cases x.request with
  | create | send => exact fun _ => trivial
  | call a v sig args trust =>
    intro ⟨b,m,e,_⟩
    subst e
    show b.sig.counted = true
    cases k : b.sig.counted with
    | true => rfl
    | false =>
      have far := uncounted_of_gaps none_ b (List.mem_filter.mpr ⟨m,by simp only [k,Bool.not_false]⟩)
      unfold Ask.elsewhere farFrom at far
      split at far
      · cases far
      · cases far

end Hence.Core.Spec
