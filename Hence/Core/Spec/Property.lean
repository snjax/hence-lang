import Hence.Core.Spec.Explained
import Hence.Core.Spec.Assume
import Hence.Core.Exec.Commit

/-!
Properties of a protocol that follow from its specification alone. A property
consists of claims with the forms of invariants. An invariant is a part of the
specification: it determines unknown values, and code that cannot keep it is
refused. A claim does nothing of this kind. It is only proved.
-/
namespace Hence.Core
namespace Spec

/-- The claims about single states. -/
def Claimed (cs : List Claim) (s : State) : Prop := ∀ c ∈ cs, c.rule.Holds s

/-- The claims about a change that `entry` makes. An entry without a signature is a plain payment. -/
def Kept (cs : List Claim) (entry : String) (s t : State) : Prop :=
  t ≠ s → ∀ c ∈ cs, entry ∉ c.except → c.rule.Keeps s t

/-- Every state that the flow commits satisfies `I`, and `K` relates it to the state before.
    During a call with a window others may change the state, but they keep `I`. Nothing is
    claimed from the first answer that breaks an assumption. -/
def Flow.Keeps (I : State → Prop) (K : State → State → Prop) : Flow → State → Prop
  | .done r, s => I r.state ∧ K s r.state
  | .fail _, _ | .stuck, _ => True
  | .call q none k, s => ∀ t a, q.keeps a = true → (k t a).Keeps I K s
  | .call q (some w) k, s => I w.state ∧ K s w.state ∧
      ∀ t a, I t → q.keeps a = true → (k t a).Keeps I K t

end Spec

def Spec.Input.entry : Spec.Input → String
  | .method signature _ => signature
  | .plain => "receive()"
  | .invalid => ""

/-- The claims hold in every history. The constructor establishes them, and every entry keeps
    them, whatever the state before it, the caller and the answers of other contracts are.
    Failed calls change nothing. An entry during a call is an entry like any other. -/
structure Spec.Fulfils (p : Spec) (cs : List Spec.Claim) : Prop where
  starts : ∀ c args, c.Real → (p.create c args).Keeps
    (fun s => Spec.Valid p s ∧ Spec.Claimed cs s) (fun _ _ => True) Spec.State.empty
  lasts : ∀ s c i, c.Real → Spec.Valid p s → Spec.Claimed cs s → (p.enter s c i).Keeps
    (fun s => Spec.Valid p s ∧ Spec.Claimed cs s) (Spec.Kept cs i.entry) s

namespace Spec
variable {p : Core.Spec} {first : Bool} {c : Ctx} {f : Frame} {cs : List Claim} {K : State → State → Prop}

/-! ### One entry, step by step -/

/-- The state before a step is valid. Nothing precedes a constructor. -/
def Good (p : Core.Spec) (cs : List Claim) (first : Bool) (s : State) : Prop :=
  first = true ∨ Valid p s ∧ Claimed cs s

/-- `Flow.Keeps` for the claims of a property. -/
def Safe (p : Core.Spec) (cs : List Claim) (K : State → State → Prop) (s : State) (f : Flow) : Prop :=
  f.Keeps (fun s => Valid p s ∧ Claimed cs s) K s

/-- Every debit is covered by the value before the commit. -/
def Covered (us : List Update) (s : State) : Prop := ∀ T ks, debits (deltas us T ks) ≤ s T ks

private theorem covered {us : List Update} {s : State}
    (h : us.all (fun u => funded (deltas us u.table u.keys) (s u.table u.keys)) = true) : Covered us s := by
  intro T ks
  by_cases m : ∃ u ∈ us, u.table = T ∧ u.keys = ks
  · obtain ⟨u,m,rfl,rfl⟩ := m
    exact of_decide_eq_true (List.all_eq_true.mp h u m)
  · have : deltas us T ks = [] := by
      simp only [deltas,List.map_eq_nil_iff,List.filter_eq_nil_iff,Bool.and_eq_true,beq_iff_eq]
      exact fun u um e => m ⟨u,um,e⟩
    simp [this,debits]

/-- No other solution is better at a place that asks for the least or the greatest value. -/
def Firm (p : Core.Spec) (first : Bool) (us : List Update) (s t : State) : Prop :=
  ∀ t', Solution p first us s t' → ∀ u ∈ us, u.Prefers t t' false

theorem commit_change {s t : State} {us : List Update} (h : commit p first s us = .ok t) :
    t = s ∧ first = false ∨
      (us ≠ [] ∨ first = true) ∧ Covered us s ∧ Solution p first us s t ∧ Firm p first us s t := by
  by_cases e : us = [] ∧ first = false
  · rw [commit,ite_eq_left e] at h
    cases h; exact .inl ⟨rfl,e.2⟩
  have some_ : us ≠ [] ∨ first = true := by
    by_cases u : us = []
    · exact .inr (by simpa [u] using e)
    · exact .inl u
  rw [commit,ite_eq_right e] at h
  split at h
  · cases h
  split at h
  · cases h
  next all =>
  refine .inr ⟨some_,covered (Classical.not_not.mp all),?_⟩
  split at h
  · split at h
    · next e => cases h; exact ⟨e.choose_spec.1,fun t' sol => (e.choose_spec.2 t' sol).1⟩
    · split at h <;> cases h
  · next known =>
    dsimp only at h
    split at h
    · cases h
    · split at h
      · next e =>
        cases h
        refine ⟨e,fun t' _ u hu => ?_⟩
        have : solved (deltas us u.table u.keys) = false := by simpa using fun x => known (List.any_eq_true.mpr ⟨u,hu,x⟩)
        have := (List.any_eq_false.mp this) u.delta (List.mem_map.mpr ⟨u,List.mem_filter.mpr ⟨hu,by simp⟩,rfl⟩)
        unfold Update.Prefers
        split <;> simp_all
      · cases h

/-- What has to be shown for the updates of one commit. -/
def Commits (p : Core.Spec) (cs : List Claim) (K : State → State → Prop) (first : Bool) (s : State)
    (us : List Update) : Prop :=
  (us ≠ [] ∨ first = true) → ∀ t, Covered us s → Changes us s t → Valid p t →
    (first = true ∨ ∀ i ∈ p.invariants, i.rule.Keeps s t) → Firm p first us s t → Claimed cs t ∧ K s t

/-- An entry that changes nothing keeps everything. -/
def Still (K : State → State → Prop) : Prop := ∀ s, K s s

theorem still_kept {entry : String} : Still (Kept cs entry) := fun _ h => absurd rfl h
theorem still_true : Still (fun _ _ => True) := fun _ => trivial

theorem Commits.ok {s t : State} {us : List Update} (still : Still K) (good : Good p cs first s)
    (h : Commits p cs K first s us) (ok : commit p first s us = .ok t) :
    (Valid p t ∧ Claimed cs t) ∧ K s t := by
  rcases commit_change ok with ⟨rfl,no⟩ | ⟨some_,cover,sol⟩
  · exact ⟨good.resolve_left (by simp [no]),still _⟩
  · have := h some_ t cover sol.1.1 sol.1.2.1 sol.1.2.2 sol.2
    exact ⟨⟨sol.1.2.1,this.1⟩,this.2⟩

theorem safe_finish {outs : List Slot} {vs : List Nat} (still : Still K) (good : Good p cs first f.state)
    (h : accepts outs vs = true → Commits p cs K first f.state f.updates) :
    Safe p cs K f.state (finish p first outs vs f) := by
  unfold finish
  split
  · trivial
  · next fits =>
    split
    · next e => exact (h (Classical.not_not.mp fits)).ok still good e
    · trivial
    · trivial

/-- A condition with a value other than zero. -/
def Yes (x : Option Nat) : Prop := ∃ v, x = some v ∧ v ≠ 0

theorem yes_some {v : Nat} : Yes (some v) ↔ v ≠ 0 := by simp [Yes]
theorem yes_none : Yes none ↔ False := by simp [Yes]
theorem yes_ite {q : Prop} [Decidable q] {a b : Option Nat} :
    Yes (if q then a else b) ↔ q ∧ Yes a ∨ ¬ q ∧ Yes b := by by_cases h : q <;> simp [h]

/-- A choice between false and a condition, as in the value of `and`, holds if both of its parts do. -/
theorem off_one {q : Prop} [Decidable q] {v : Nat} : ((if q then 0 else v) = 1) ↔ ¬ q ∧ v = 1 := by
  by_cases h : q <;> simp [h]
theorem on_one {q : Prop} [Decidable q] {v : Nat} : ((if q then v else 0) = 1) ↔ q ∧ v = 1 := by
  by_cases h : q <;> simp [h]

theorem unpaid {q : Prop} {payable : Bool} (h : q ∨ payable = true) (no : payable = false) : q :=
  h.resolve_right (by simp [no])

/-- The numbers of a call fit their words, and the contract has what the caller paid. -/
theorem real_facts (real : c.Real) : c.sender < 2^160 ∧ c.self < 2^160 ∧ c.value < 2^256 ∧
    c.balance < 2^256 ∧ c.time < 2^256 ∧ c.value ≤ c.balance := ⟨real.1,real.2,real.3,real.4,real.5,real.6⟩

/- Each rule gives names to the values that a step computes. -/

theorem safe_bind {e : Expr} {next : Frame → Flow}
    (h : ∀ v, f.eval c e = some v → Safe p cs K f.state (next (f.bind [v]))) :
    Safe p cs K f.state ((Step.bind e).run p first c f next) := by
  unfold Step.run; dsimp only
  split
  · next e => exact h _ e
  · trivial

theorem safe_choose {k : Choice} {test : Expr} {next : Frame → Flow}
    (h : ∀ n, k.Picks (fun n => test.True f.state c (f.env ++ [n])) n → Safe p cs K f.state (next (f.bind [n]))) :
    Safe p cs K f.state ((Step.choose k test).run p first c f next) := by
  unfold Step.run; dsimp only
  split
  · next e => exact h _ e.choose_spec
  · split <;> trivial

theorem safe_require {test : Expr} {why : Reason} {next : Frame → Flow}
    (h : Yes (f.eval c test) → Safe p cs K f.state (next f)) :
    Safe p cs K f.state ((Step.require test why).run p first c f next) := by
  unfold Step.run; dsimp only
  split
  · trivial
  · trivial
  · next v no e => exact h (by rw [e]; exact yes_some.mpr no)

theorem safe_write {table : String} {keys : List Expr} {change : Change} {next : Frame → Flow}
    (h : ∀ ks d, f.evalAll c keys = some ks → change.eval f c = some d →
      Safe p cs K f.state (next {f with updates := f.updates ++ [⟨table,ks,d⟩]})) :
    Safe p cs K f.state ((Step.write table keys change).run p first c f next) := by
  unfold Step.run; dsimp only
  split
  · next a b => exact h _ _ a b
  · trivial

theorem safe_emit {event : String} {es : List Expr} {next : Frame → Flow} {d}
    (found : p.events.find? (·.name == event) = some d)
    (h : ∀ vs logs, f.evalAll c es = some vs →
      accepts (d.inputs.map Prod.fst) vs = true → Safe p cs K f.state (next {f with logs})) :
    Safe p cs K f.state ((Step.emit event es).run p first c f next) := by
  unfold Step.run; dsimp only
  split
  · next a b =>
    split
    · next fits =>
      cases found.symm.trans b
      exact h _ _ a fits
    · trivial
  · trivial

/-- The answer of an endpoint with an assumption obeys it. -/
def Trust.Obeyed (trust : Trust) (args results : List Nat) : Prop :=
  match trust with
  | .assumed _ law => lawful law args results = true
  | _ => True

theorem obeyed_law {x : String} {law : Expr} {args results : List Nat}
    (h : (Trust.assumed x law).Obeyed args results) : law.eval .empty nobody (args ++ results) = some 1 := by
  simpa [Trust.Obeyed,lawful] using h

private theorem obeyed {a v : Nat} {sig : Signature} {args rs : List Nat} {trust : Trust}
    (h : (Request.call a v sig args trust).keeps (.returned rs) = true) : trust.Obeyed args rs := by
  cases trust <;> first | exact h | trivial

theorem safe_call {target value : Expr} {sig : Signature} {es : List Expr} {trust : Trust}
    {next : Frame → Flow}
    (h : ∀ a vs v rs, f.eval c target = some a → f.evalAll c es = some vs → f.eval c value = some v →
      accepts sig.inputs vs = true → v < 2^256 → accepts sig.outputs rs = true → trust.Obeyed vs rs → Safe p cs K f.state (next (f.bind rs))) :
    Safe p cs K f.state ((Step.call target sig es value trust []).run p first c f next) := by
  unfold Step.run; dsimp only
  split
  · next a b d =>
    split
    · trivial
    · next fits =>
      rw [ite_eq_left rfl]
      intro t r keeps
      cases r with
      | failed => trivial
      | returned rs =>
        dsimp only
        split
        · next out => exact h _ _ _ _ a b d (Classical.not_not.mp fits).1 (Classical.not_not.mp fits).2 out (obeyed keeps)
        · trivial
  · trivial

/-- With a window the call commits first, and the state after it is only known to be valid. -/
theorem safe_window {target value : Expr} {sig : Signature} {es : List Expr} {trust : Trust}
    {during : List String} {next : Frame → Flow} (some_ : during ≠ []) (still : Still K)
    (good : Good p cs first f.state) (now : Commits p cs K first f.state f.updates)
    (h : ∀ vs v rs t, f.evalAll c es = some vs → f.eval c value = some v → accepts sig.inputs vs = true →
      v < 2^256 → accepts sig.outputs rs = true → trust.Obeyed vs rs → Valid p t → Claimed cs t →
      Safe p cs K t (next {f with state := t, updates := [], env := f.env ++ rs})) :
    Safe p cs K f.state ((Step.call target sig es value trust during).run p first c f next) := by
  unfold Step.run; dsimp only
  split
  · next a b =>
    split
    · trivial
    · next fits =>
      split
      · next e =>
        have := now.ok still good e
        refine ⟨this.1,this.2,fun t r valid keeps => ?_⟩
        cases r with
        | failed => trivial
        | returned rs =>
          dsimp only
          split
          · next out => exact h _ _ _ t a b (Classical.not_not.mp fits).1 (Classical.not_not.mp fits).2 out (obeyed keeps) valid.1 valid.2
          · trivial
      · trivial
      · trivial
  · trivial

theorem safe_send {target value : Expr} {next : Frame → Flow}
    (h : ∀ v, f.eval c value = some v → v < 2^256 → Safe p cs K f.state (next f)) :
    Safe p cs K f.state ((Step.send target value).run p first c f next) := by
  unfold Step.run; dsimp only
  split
  · next b =>
    split
    · trivial
    · next fits =>
      intro t r _
      cases r with
      | failed => trivial
      | returned _ => exact h _ b (Nat.not_le.mp fits)
  · trivial

theorem safe_create {name : String} {inputs : List Slot} {es : List Expr} {value : Expr} {next : Frame → Flow}
    (h : ∀ vs v a, f.evalAll c es = some vs → f.eval c value = some v → accepts inputs vs = true →
      v < 2^256 → a ≠ 0 → a < 2^160 → Safe p cs K f.state (next (f.bind [a]))) :
    Safe p cs K f.state ((Step.create name inputs es value).run p first c f next) := by
  unfold Step.run; dsimp only
  split
  · next b d =>
    split
    · trivial
    · next fits =>
      intro t r _
      dsimp only
      split
      · split
        · next small => exact h _ _ _ b d (Classical.not_not.mp fits).1 (Classical.not_not.mp fits).2 small.1 small.2
        · trivial
      · trivial
  · trivial

theorem safe_stop {back : List Nat → Frame → Flow} {next : Frame → Flow} (h : Safe p cs K f.state (next f)) :
    Safe p cs K f.state (Body.stop.run p first c f back next) := h

theorem safe_ret {es : List Expr} {back : List Nat → Frame → Flow} {next : Frame → Flow}
    (h : ∀ vs, f.evalAll c es = some vs → Safe p cs K f.state (back vs f)) :
    Safe p cs K f.state ((Body.ret es).run p first c f back next) := by
  rw [Body.run]
  split
  · next e => exact h _ e
  · trivial

theorem safe_step {line : Nat} {names : List String} {st : Step} {rest : Body}
    {back : List Nat → Frame → Flow} {next : Frame → Flow}
    (h : Safe p cs K f.state (st.run p first c f fun g => rest.run p first c g back next)) :
    Safe p cs K f.state ((Body.step line names st rest).run p first c f back next) := h

theorem safe_branch {line : Nat} {test : Expr} {yes no rest : Body}
    {back : List Nat → Frame → Flow} {next : Frame → Flow}
    (left : Yes (f.eval c test) → Safe p cs K f.state
      (yes.run p first c f back fun g => rest.run p first c {g with env := f.env} back next))
    (right : f.eval c test = some 0 → Safe p cs K f.state
      (no.run p first c f back fun g => rest.run p first c {g with env := f.env} back next)) :
    Safe p cs K f.state ((Body.branch line test yes no rest).run p first c f back next) := by
  rw [Body.run]
  split
  · trivial
  · next e => exact right e
  · next v no e => exact left (by rw [e]; exact yes_some.mpr no)

theorem safe_inline {line : Nat} {name : String} {names : List String} {args : List Expr} {body rest : Body}
    {back : List Nat → Frame → Flow} {next : Frame → Flow}
    (h : ∀ vs, f.evalAll c args = some vs → Safe p cs K f.state
      (body.run p first c {f with env := vs}
        (fun vs g => rest.run p first c {g with env := f.env ++ vs} back next)
        ((fun vs g => rest.run p first c {g with env := f.env ++ vs} back next) []))) :
    Safe p cs K f.state ((Body.inline line name names args body rest).run p first c f back next) := by
  rw [Body.run]
  split
  · trivial
  · next e => exact h _ e

theorem change_at {us : List Update} {s t : State} (h : Changes us s t) (T : String) (ks : List Nat) :
    if solved (deltas us T ks) then credits (deltas us T ks) ≤ t T ks
    else t T ks = result (deltas us T ks) (s T ks) := h T ks
theorem cover_at {us : List Update} {s : State} (h : Covered us s) (T : String) (ks : List Nat) :
    debits (deltas us T ks) ≤ s T ks := h T ks
theorem every_at {tys : List Ty} {e : Expr} {s : State} (h : (Rule.every tys e).Holds s) (ks : List Nat)
    (fit : keysFit tys ks) : e.True s nobody ks := h ks fit

theorem Changes.still {us : List Update} {s t : State} {T : String} {xs : List (List Nat)} (h : Changes us s t)
    (cover : ∀ u ∈ us, u.table = T → u.keys ∈ xs) : ∀ k, k ∉ xs → t T k = s T k := by
  intro k no
  have none : deltas us T k = [] := by
    simp only [deltas,List.map_eq_nil_iff,List.filter_eq_nil_iff,Bool.and_eq_true,beq_iff_eq]
    exact fun u m e => no (e.2 ▸ cover u m e.1)
  have := h T k
  rw [none] at this
  exact this

/-- A rule about a state alone is like a claim after a commit that changes nothing. -/
theorem rests {r : Rule} (h : ∀ s, Covered [] s → Changes [] s s → Valid p s → r.Holds s) : ∀ s, Valid p s → r.Holds s :=
  fun s valid => h s (fun _ _ => Nat.zero_le _) (fun _ _ => rfl) valid

/-! ### Claims one by one -/

theorem claimed_nil {s : State} : Claimed [] s := by simp [Claimed]
theorem claimed_cons {x : Claim} {s : State} (h : x.rule.Holds s) (rest : Claimed cs s) : Claimed (x :: cs) s := by
  simpa [Claimed] using ⟨h,rest⟩

theorem kept_nil {entry : String} {s t : State} : Kept [] entry s t := by simp [Kept]
theorem kept_cons {entry : String} {x : Claim} {s t : State} (h : x.rule.Keeps s t) (rest : Kept cs entry s t) :
    Kept (x :: cs) entry s t := by
  intro ne y m
  rcases List.mem_cons.mp m with rfl | m
  · exact fun _ => h
  · exact rest ne y m
/-- The claim leaves out this method. -/
theorem kept_free {entry : String} {x : Claim} {s t : State} (free : entry ∈ x.except) (rest : Kept cs entry s t) :
    Kept (x :: cs) entry s t := by
  intro ne y m
  rcases List.mem_cons.mp m with rfl | m
  · exact fun no => absurd free no
  · exact rest ne y m

/-- What a list of rules says at its place `i`. -/
theorem invariant_at {s : State} (valid : Valid p s) (i : Nat) (x : Invariant) (e : p.invariants[i]? = some x) :
    x.rule.Holds s := valid.2 x (List.mem_of_getElem? e)
theorem claim_at {s : State} (h : Claimed cs s) (i : Nat) (x : Claim) (e : cs[i]? = some x) :
    x.rule.Holds s := h x (List.mem_of_getElem? e)
theorem keeps_at {s t : State} (h : first = true ∨ ∀ i ∈ p.invariants, i.rule.Keeps s t) (no : first = false)
    (i : Nat) (x : Invariant) (e : p.invariants[i]? = some x) : x.rule.Keeps s t :=
  h.resolve_left (by simp [no]) x (List.mem_of_getElem? e)
theorem type_at {s : State} (valid : Valid p s) (i : Nat) (x : Table) (e : p.tables[i]? = some x)
    (ks : List Nat) : x.value.has (s x.name ks) = true := valid.1 x (List.mem_of_getElem? e) ks


/-- What a sum says about the entries that changed. `xs` contains all of them, and they belong to objects. -/
theorem sum_moves {T : String} {tys : List Ty} {e : Expr} {us : List Update} {s t : State} (old : (Rule.whole T tys e).Holds s)
    (new : (Rule.whole T tys e).Holds t) (change : Changes us s t) (xs : List (List Nat)) (nd : xs.Nodup)
    (real : ∀ k ∈ xs, keysFit tys k) (cover : ∀ u ∈ us, u.table = T → u.keys ∈ xs) :
    ∃ n m, e.eval s nobody [] = some n ∧ e.eval t nobody [] = some m ∧
      n + (xs.map (t T)).sum = m + (xs.map (s T)).sum ∧ (xs.map (s T)).sum ≤ n ∧ (xs.map (t T)).sum ≤ m := by
  obtain ⟨n,hn,a⟩ := Rule.whole_holds.mp old
  obtain ⟨m,hm,b⟩ := Rule.whole_holds.mp new
  exact ⟨n,m,hn,hm,a.diff b xs nd real (change.still cover),a.le xs nd real,b.le xs nd real⟩

/-- What a sum with few objects says about all of them. -/
theorem sum_whole {T : String} {tys : List Ty} {e : Expr} {s : State} (h : (Rule.whole T tys e).Holds s) (xs : List (List Nat))
    (nd : xs.Nodup) (real : ∀ k ∈ xs, keysFit tys k) (many : howMany tys = some xs.length) :
    ∃ n, e.eval s nobody [] = some n ∧ (xs.map (s T)).sum = n :=
  have ⟨n,hn,a⟩ := Rule.whole_holds.mp h
  ⟨n,hn,a.whole xs nd real many⟩

/-- The same after a constructor, where all tables were empty. -/
theorem sum_starts {T : String} {tys : List Ty} {e : Expr} {us : List Update} {t : State}
    (new : (Rule.whole T tys e).Holds t) (change : Changes us .empty t) (xs : List (List Nat)) (nd : xs.Nodup)
    (real : ∀ k ∈ xs, keysFit tys k) (cover : ∀ u ∈ us, u.table = T → u.keys ∈ xs) :
    ∃ m, e.eval t nobody [] = some m ∧ (xs.map (t T)).sum = m := by
  obtain ⟨m,hm,b⟩ := Rule.whole_holds.mp new
  have eq := (Total.empty T tys).diff b xs nd real (change.still cover)
  have none := (Total.empty T tys).le xs nd real
  exact ⟨m,hm,by omega⟩

/-- A sum stays right if both sides change by the same amount. -/
theorem sum_kept {T : String} {tys : List Ty} {e : Expr} {us : List Update} {s t : State} {n : Nat} (old : Total s T tys n)
    (change : Changes us s t) (xs : List (List Nat)) (nd : xs.Nodup) (real : ∀ k ∈ xs, keysFit tys k)
    (cover : ∀ u ∈ us, u.table = T → u.keys ∈ xs)
    (h : (xs.map (s T)).sum ≤ n → ∃ m, e.eval t nobody [] = some m ∧ n + (xs.map (t T)).sum = m + (xs.map (s T)).sum) :
    (Rule.whole T tys e).Holds t := by
  obtain ⟨m,hm,eq⟩ := h (old.le xs nd real)
  exact Rule.whole_holds.mpr ⟨m,hm,old.move xs nd real (change.still cover) eq⟩

theorem sum_old {T : String} {tys : List Ty} {e : Expr} {s : State} {q : Prop} (old : (Rule.whole T tys e).Holds s)
    (h : ∀ n, e.eval s nobody [] = some n → Total s T tys n → q) : q := by
  obtain ⟨n,hn,a⟩ := Rule.whole_holds.mp old
  exact h n hn a

/-! ### Sums over a part of the records

The outer keys of a rule are those of its `each`. At given outer keys only a few records matter to a method, and `adds` adds up
their summands. All others stay as they were. -/

/-- What the rule says at the outer keys `ks`. -/
def SumAt (tys : List Ty) (part total : Expr) (s : State) (ks : List Nat) : Prop :=
  ∃ f n, total.eval s nobody ks = some n ∧ (∀ k, keysFit tys k → part.eval s nobody (ks ++ k) = some (f k)) ∧ Adds tys f n

/-- The summands at the places `xs`, added up. -/
def Expr.adds (e : Expr) (s : State) (ks : List Nat) : List (List Nat) → Option Nat
  | [] => some 0
  | x :: xs => do return (← e.eval s nobody (ks ++ x)) + (← e.adds s ks xs)

/-- Outside of the places `xs` each summand is what it was. -/
def Expr.Still (e : Expr) (tys : List Ty) (s t : State) (ks : List Nat) (xs : List (List Nat)) : Prop :=
  ∀ k, keysFit tys k → k ∉ xs → e.eval t nobody (ks ++ k) = e.eval s nobody (ks ++ k)

section
variable {outer tys : List Ty} {part total : Expr} {s t : State} {ks : List Nat} {n : Nat}

theorem adds_map {f : List Nat → Nat} (each : ∀ k, keysFit tys k → part.eval s nobody (ks ++ k) = some (f k)) :
    ∀ xs : List (List Nat), (∀ k ∈ xs, keysFit tys k) → part.adds s ks xs = some (xs.map f).sum
  | [], _ => rfl
  | x :: xs, real => by
    rw [Expr.adds,each x (real x List.mem_cons_self),adds_map each xs fun k m => real k (List.mem_cons_of_mem _ m)]
    rfl

theorem adds_some : ∀ {xs : List (List Nat)} {n : Nat}, part.adds s ks xs = some n →
    ∀ k ∈ xs, ∃ v, part.eval s nobody (ks ++ k) = some v
  | [], _, _, k, m => by cases m
  | x :: xs, n, h, k, m => by
    rw [Expr.adds] at h
    cases a : part.eval s nobody (ks ++ x) with
    | none => simp [a] at h
    | some v =>
      cases b : part.adds s ks xs with
      | none => simp [a,b] at h
      | some w =>
        rcases List.mem_cons.mp m with rfl | m
        · exact ⟨v,a⟩
        · exact adds_some b k m

theorem sum_at (h : (Rule.sum outer tys part total).Holds s) (ks : List Nat) (fit : keysFit outer ks) : SumAt tys part total s ks :=
  h ks fit

/-- What the sums before and after a change say about the places `xs`. -/
theorem part_moves (old : SumAt tys part total s ks) (new : SumAt tys part total t ks) (xs : List (List Nat)) (nd : xs.Nodup)
    (real : ∀ k ∈ xs, keysFit tys k) (still : part.Still tys s t ks xs) :
    ∃ n m a b, total.eval s nobody ks = some n ∧ total.eval t nobody ks = some m ∧ part.adds s ks xs = some a ∧
      part.adds t ks xs = some b ∧ n + b = m + a ∧ a ≤ n ∧ b ≤ m := by
  obtain ⟨f,n,hn,ef,a⟩ := old
  obtain ⟨g,m,hm,eg,b⟩ := new
  exact ⟨n,m,_,_,hn,hm,adds_map ef xs real,adds_map eg xs real,
    a.diff b xs nd real fun k o no => Option.some.inj ((eg k o).symm.trans ((still k o no).trans (ef k o))),a.le xs nd real,b.le xs nd real⟩

/-- What a sum says about some places in one state. -/
theorem part_at (h : SumAt tys part total s ks) (xs : List (List Nat)) (nd : xs.Nodup) (real : ∀ k ∈ xs, keysFit tys k) :
    ∃ n a, total.eval s nobody ks = some n ∧ part.adds s ks xs = some a ∧ a ≤ n := by
  obtain ⟨f,n,hn,ef,a⟩ := h
  exact ⟨n,_,hn,adds_map ef xs real,a.le xs nd real⟩

/-- A sum of which nothing counts. -/
theorem part_zero (h : SumAt tys part total s ks) (zero : ∀ k, keysFit tys k → part.eval s nobody (ks ++ k) = some 0) :
    total.eval s nobody ks = some 0 := by
  obtain ⟨f,n,hn,ef,a⟩ := h
  rw [hn,a.unique ((Adds.zero tys).congr fun k o => Option.some.inj ((ef k o).symm.trans (zero k o)))]

/-- A sum over records that nobody has written to. -/
theorem part_blank (blank : ∀ k, keysFit tys k → part.eval .empty nobody (ks ++ k) = some 0)
    (none : total.eval .empty nobody ks = some 0) : SumAt tys part total .empty ks := ⟨_,_,none,blank,.zero tys⟩

/-- A sum stays right if both sides change by the same amount. -/
theorem part_kept (old : SumAt tys part total s ks) (xs : List (List Nat)) (nd : xs.Nodup) (real : ∀ k ∈ xs, keysFit tys k)
    (still : part.Still tys s t ks xs)
    (h : ∀ n x, total.eval s nobody ks = some n → part.adds s ks xs = some x → x ≤ n →
      ∃ m y, total.eval t nobody ks = some m ∧ part.adds t ks xs = some y ∧ n + y = m + x) : SumAt tys part total t ks := by
  obtain ⟨f,n,hn,each,a⟩ := old
  obtain ⟨m,y,hm,hy,eq⟩ := h n _ hn (adds_map each xs real) (a.le xs nd real)
  have eg (k) (o : keysFit tys k) : part.eval t nobody (ks ++ k) = some ((part.eval t nobody (ks ++ k)).getD 0) := by
    by_cases mem : k ∈ xs
    · obtain ⟨v,e⟩ := adds_some hy k mem; rw [e]; rfl
    · rw [still k o mem,each k o]; rfl
  refine ⟨_,m,hm,eg,a.move xs nd real (fun k o no => ?_) ?_⟩
  · show (part.eval t nobody (ks ++ k)).getD 0 = f k
    rw [still k o no,each k o]; rfl
  · rw [Option.some.inj ((adds_map eg xs real).symm.trans hy)]; exact eq
end

/-- Values in the order of their slots. -/
def Slotted : List Slot → List Nat → Prop
  | [], [] => True
  | s :: ss, n :: ns => s.accepts n = true ∧ Slotted ss ns
  | _, _ => False

/-- Remembers the arguments of a method while a proof replaces them by equal values. -/
def Given (_names : List String) (_args : List Nat) : Prop := True

theorem args_given (names : List String) (args : List Nat) : Given names args := trivial

theorem fits_all {slots : List Slot} {q : List Nat → Prop} (h : ∀ xs, Slotted (flat slots) xs → q xs) :
    ∀ xs, accepts slots xs = true → q xs := by
  intro xs fit
  refine h xs ?_
  unfold accepts at fit
  generalize flat slots = ss at fit
  induction ss generalizing xs with
  | nil => cases xs <;> simp [Slotted] at fit ⊢
  | cons s ss ih => cases xs with
    | nil => simp at fit
    | cons x xs =>
      simp only [List.length_cons,List.zip_cons_cons,List.all_cons,Bool.and_eq_true,beq_iff_eq,Nat.add_right_cancel_iff] at fit
      exact ⟨fit.2.1,ih xs (by simp [fit.1,fit.2.2])⟩
theorem accepts_slotted {slots : List Slot} {xs : List Nat} (h : accepts slots xs = true) : Slotted (flat slots) xs :=
  fits_all (q := Slotted (flat slots)) (fun _ h => h) xs h
theorem fits_nil {q : List Nat → Prop} (h : q []) : ∀ xs, Slotted [] xs → q xs := by
  intro xs fit; cases xs <;> first | exact h | exact fit.elim
theorem fits_cons {s : Slot} {ss : List Slot} {q : List Nat → Prop}
    (h : ∀ x, s.accepts x = true → ∀ xs, Slotted ss xs → q (x :: xs)) : ∀ xs, Slotted (s :: ss) xs → q xs := by
  intro xs fit; cases xs with
  | nil => exact fit.elim
  | cons x xs => exact h x fit.1 xs fit.2

/-- The smallest and the greatest solution have a neighbour that is none. -/
theorem picks_next {k : Choice} {q : Nat → Prop} {n : Nat} (h : k.Picks q n) :
    q n ∧ match k with | .only => True | .least => q (n-1) → n = 0 | .greatest => ¬ q (n+1) := by
  cases k with
  | only => exact ⟨h.1,trivial⟩
  | least => exact ⟨h.1,fun x => by have := h.2 _ x; omega⟩
  | greatest => exact ⟨h.1,fun x => by have := h.2 _ x; omega⟩

/-- What a value `v` would have to satisfy at one place of a commit. The rules in `rs` read the place. -/
def Suits (first : Bool) (us : List Update) (s t : State) (T : String) (ks : List Nat) (ty : Ty) (rs : List Rule)
    (v : Nat) : Prop :=
  credits (deltas us T ks) ≤ v ∧ ty.has v = true ∧
    ∀ r ∈ rs, r.Holds (t.puts [(T,ks,v)]) ∧ (first = true ∨ r.Keeps s (t.puts [(T,ks,v)]))

private theorem firm_at {s t : State} {us : List Update} (firm : Firm p first us s t) (change : Changes us s t)
    (valid : Valid p t) (keeps : first = true ∨ ∀ i ∈ p.invariants, i.rule.Keeps s t)
    (T : String) (ks : List Nat) (k : Choice) (v : Nat) (here : ⟨T,ks,.solve k⟩ ∈ us) (rs : List Rule)
    (all : ((p.invariants.map (·.rule)).filter fun r => r.reads T || r.sums? T) = rs) (ty : Ty)
    (types : (p.tables.all fun x => x.name != T || decide (x.value = ty)) = true)
    (better : ¬ (Update.mk T ks (.solve k)).Prefers t (t.puts [(T,ks,v)]) false) :
    ¬ Suits first us s t T ks ty rs v := by
  intro ⟨most,fit,rules⟩
  subst all
  let t' := t.puts [(T,ks,v)]
  have other : ∀ T', T' ≠ T → t' T' = t T' := by
    intro T' ne; funext ks'; simp [t',State.puts,ne]
  have same (c env) (e : Expr) (no : e.reads T = false) : e.eval t' c env = e.eval t c env :=
    reads_eval c env e fun T' h => other T' fun x => by simp [x ▸ h] at no
  refine better (firm t' ⟨fun T' ks' => ?_,⟨fun x hx ks' => ?_,fun i hi => ?_⟩,?_⟩ _ here)
  · by_cases e : T' = T ∧ ks' = ks
    · obtain ⟨rfl,rfl⟩ := e
      have : solved (deltas us T' ks') = true :=
        List.any_eq_true.mpr ⟨.solve k,List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨here,by simp⟩,rfl⟩,rfl⟩
      simpa [this,t',State.puts] using most
    · have eq : t' T' ks' = t T' ks' := by simp only [t',State.puts,ite_eq_right e]
      simpa only [eq] using change T' ks'
  · have old := valid.1 x hx ks'
    by_cases e : x.name = T ∧ ks' = ks
    · have : x.value = ty := by simpa [e.1] using List.all_eq_true.mp types x hx
      simpa [t',State.puts,e,this] using fit
    · simpa only [t',State.puts,ite_eq_right e] using old
  · cases reads : (i.rule.reads T || i.rule.sums? T) with
    | true => exact (rules i.rule (List.mem_filter.mpr ⟨List.mem_map_of_mem hi,reads⟩)).1
    | false =>
      have old := valid.2 i hi
      revert old reads
      cases i.rule <;> simp only [Bool.or_eq_false_iff] <;> intro no old
      · exact (same _ _ _ no.1).trans old
      · exact fun keys fit => (same _ _ _ no.1).trans (old keys fit)
      · have ⟨part,total⟩ := Rule.sum_unread no.1 no.2
        exact Rule.sum_same (fun _ => (same _ _ _ part).symm) (fun _ => (same _ _ _ total).symm) old
      · trivial
  · by_cases start : first = true
    · exact .inl start
    refine .inr fun i hi => ?_
    have keeps := keeps.resolve_left start
    cases reads : (i.rule.reads T || i.rule.sums? T) with
    | true =>
      exact (rules i.rule (List.mem_filter.mpr ⟨List.mem_map_of_mem hi,reads⟩)).2.resolve_left start
    | false =>
      have old := keeps i hi
      revert old reads
      cases i.rule <;> simp only [Rule.reads,Rule.Keeps,Bool.or_eq_false_iff] <;> intro no old
      · trivial
      · trivial
      · trivial
      · rw [same _ _ _ no.1.1,same _ _ _ no.1.2]; exact old

/-- The least value of a field, and the greatest one, have a neighbour that does not suit. -/
theorem firm_next {s t : State} {us : List Update} (firm : Firm p first us s t) (change : Changes us s t)
    (valid : Valid p t) (keeps : first = true ∨ ∀ i ∈ p.invariants, i.rule.Keeps s t)
    (T : String) (ks : List Nat) (k : Choice) (here : ⟨T,ks,.solve k⟩ ∈ us) (rs : List Rule)
    (all : ((p.invariants.map (·.rule)).filter fun r => r.reads T || r.sums? T) = rs) (ty : Ty)
    (types : (p.tables.all fun x => x.name != T || decide (x.value = ty)) = true) :
    match k with
    | .only => True
    | .least => Suits first us s t T ks ty rs (t T ks - 1) → t T ks = 0
    | .greatest => ¬ Suits first us s t T ks ty rs (t T ks + 1) := by
  have at_ := fun v => firm_at firm change valid keeps T ks k v here rs all ty types
  cases k with
  | only => trivial
  | least =>
    intro suits
    refine Classical.byContradiction fun some_ => at_ _ (fun x => ?_) suits
    simp only [Update.Prefers,Bool.false_eq_true,ite_false,State.puts,and_self,ite_true] at x; omega
  | greatest =>
    refine at_ _ fun x => ?_
    simp only [Update.Prefers,Bool.false_eq_true,ite_false,State.puts,and_self,ite_true] at x; omega

/-! ### All entries -/

/-- The claim about one method. The engine proves it for each of them. -/
def Method.Safe (p : Core.Spec) (cs : List Claim) (entry : String) (m : Method) : Prop :=
  ∀ s c args, c.Real → Valid p s → Claimed cs s → accepts m.inputs args = true →
    (c.value = 0 ∨ m.payable = true) →
    Spec.Safe p cs (Kept cs entry) s (m.body.run p false c {state := s, env := args}
      (finish p false m.outputs) (finish p false m.outputs []))

def Method.Starts (p : Core.Spec) (cs : List Claim) (m : Method) : Prop :=
  ∀ c args, c.Real → accepts m.inputs args = true → (c.value = 0 ∨ m.payable = true) →
    Spec.Safe p cs (fun _ _ => True) State.empty (m.body.run p true c {state := State.empty, env := args}
      (finish p true m.outputs) (finish p true m.outputs []))

theorem flow_safe {m : Method} {s : State} {args : List Nat}
    (h : accepts m.inputs args = true → (c.value = 0 ∨ m.payable = true) →
      Safe p cs K s (m.body.run p first c {state := s, env := args}
        (finish p first m.outputs) (finish p first m.outputs []))) :
    Safe p cs K s (m.flow p first s c args) := by
  unfold Method.flow
  split
  · trivial
  · next fits =>
    split
    · trivial
    · next pays =>
      refine h (Classical.not_not.mp fits) ?_
      by_cases z : c.value = 0
      · exact .inl z
      · exact .inr (by simpa [z] using pays)

/-- The claims hold in every history if the constructor and each method keep them. -/
theorem fulfils (start : p.creation.Starts p cs) (each : ∀ m ∈ p.methods, m.Safe p cs m.canonical)
    (pay : ∀ m ∈ p.receive, m.Safe p cs "receive()") : p.Fulfils cs where
  starts c args real := flow_safe fun fits pays => start c args real fits pays
  lasts s c i real valid claimed := by
    cases i with
    | invalid => trivial
    | plain =>
      show Safe p cs _ s (p.enter s c .plain)
      unfold Spec.enter; dsimp only
      split
      · next m e => exact flow_safe fun fits pays => pay m e s c [] real valid claimed fits pays
      · trivial
    | method sig args =>
      show Safe p cs _ s (p.enter s c (.method sig args))
      unfold Spec.enter; dsimp only
      split
      · next m e =>
        have name : m.canonical = sig := by simpa using List.find?_some e
        exact flow_safe fun fits pays => name ▸
          each m (List.mem_of_find?_eq_some e) s c args real valid claimed fits pays
      · trivial

end Spec
end Hence.Core
