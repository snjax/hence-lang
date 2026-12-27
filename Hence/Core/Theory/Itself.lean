import Hence.Core.Theory.Asks
import Hence.Core.Theory.Words

/-!
Can a contract call itself? Its source tells: such a call comes back only if the method that it asks for is open meanwhile, so it stands in the
`during` of this very call. Where no call is like this, no entry of any life has the contract as its caller (`Life.never_itself`).
-/
namespace Hence.Core.Spec

/- A selector is a concrete Keccak hash. Nothing here depends on its value. -/
attribute [local irreducible] EVM.methodID

/-- The methods of `p` that this call enters if it goes to `p` itself. The selector counts, as on the chain, and not the name. -/
def Ask.enters (p : Core.Spec) (a : Ask) : List Method :=
  p.methods.filter fun m => a.during.contains m.name && EVM.methodID m.canonical == EVM.methodID a.sig.canonical

/-- The methods of `p` that answer this static call if it goes to `p` itself. On the chain a view answers while `p` waits, and so can any other
    method that writes nothing on its way, whatever the source calls it. A common history has no such call, since the caller of an entry is never
    the contract itself (`Call.Fits.stranger`). -/
def Ask.reads (p : Core.Spec) (a : Ask) : List Method :=
  p.methods.filter fun m => a.sig.view && EVM.methodID m.canonical == EVM.methodID a.sig.canonical

/-- Computed from the source: no call of `p` can come back to `p`. -/
def neverItself (p : Core.Spec) : Bool := (asks p).all fun a => (a.enters p).isEmpty

/-- Every window of the flow belongs to one of these calls, and opens what its `during` says. -/
def Flow.Lets (as : List Ask) : Flow → Prop
  | .done _ | .fail _ | .stuck => True
  | .call q w k => (∀ v, w = some v → ∃ a ∈ as, v.methods = a.during ∧ ∃ to n args trust, q = .call to n a.sig args trust) ∧ ∀ s a, (k s a).Lets as

section
variable {p : Core.Spec} {c : Ctx} {first : Bool} {as : List Ask}

private theorem finish_lets {outs : List Slot} {vs : List Nat} {f : Frame} : (finish p first outs vs f).Lets as := by
  unfold finish
  split
  · trivial
  · split <;> trivial

private theorem step_lets {f : Frame} {next : Frame → Flow} {line : Nat} (st : Step) (sub : st.requests line ⊆ as) (ok : ∀ g, (next g).Lets as) :
    (st.run p first c f next).Lets as := by
  cases st with
  | call target sig _ _ _ during =>
    have mem := sub (List.mem_singleton.mpr rfl)
    unfold Step.run
    dsimp only
    repeat' first
      | trivial
      | exact ok _
      | (refine ⟨(by intro v e; cases e; exact ⟨_,mem,rfl,_,_,_,_,rfl⟩),fun s a => ?_⟩; dsimp only)
      | (refine ⟨(by intro v e; cases e),fun s a => ?_⟩; dsimp only)
      | split
  | _ =>
    unfold Step.run
    dsimp only
    repeat' first
      | trivial
      | exact ok _
      | (refine ⟨(by intro v e; cases e),fun s a => ?_⟩; dsimp only)
      | split

private theorem body_lets (body : Body) : body.requests ⊆ as → ∀ {f : Frame} {back : List Nat → Frame → Flow} {next : Frame → Flow},
    (∀ vs g, (back vs g).Lets as) → (∀ g, (next g).Lets as) → (body.run p first c f back next).Lets as := by
  induction body with
  | stop => intro _ f back next _ hn; exact hn _
  | ret es => intro _ f back next hb _; rw [Body.run]; split; exact hb _ _; trivial
  | step _ _ st rest ih =>
    intro sub f back next hb hn
    have ⟨one,more⟩ := List.append_subset.mp sub
    rw [Body.run]; exact step_lets st one fun g => ih more hb hn
  | branch _ test yes no rest iy ino ir =>
    intro sub f back next hb hn
    have ⟨two,more⟩ := List.append_subset.mp sub
    have ⟨y,n⟩ := List.append_subset.mp two
    rw [Body.run]
    split
    · trivial
    · exact ino n hb fun g => ir more hb hn
    · exact iy y hb fun g => ir more hb hn
  | inline _ _ _ args body rest ib ir =>
    intro sub f back next hb hn
    have ⟨one,more⟩ := List.append_subset.mp sub
    rw [Body.run]
    split
    · trivial
    · exact ib one (fun vs g => ir more hb hn) fun g => ir more hb hn

theorem enter_lets (s : State) (i : Input) : (p.enter s c i).Lets (asks p) := by
  have flow (m : Method) (mem : m ∈ p.methods ++ p.receive.toList) (args : List Nat) : (m.flow p false s c args).Lets (asks p) := by
    unfold Method.flow
    split
    · trivial
    split
    · trivial
    exact body_lets m.body (fun _ h => List.mem_flatMap.mpr ⟨m,mem,h⟩) (fun _ _ => finish_lets) fun _ => finish_lets
  unfold Spec.enter
  split
  · trivial
  · split
    next m e => exact flow m (by simp [e]) _
    · trivial
  · split
    next m e => exact flow m (by simp [List.mem_of_find?_eq_some e]) _
    · trivial

theorem entry_lets {d : Doors} {s : State} {i : Input} : (entry p d s c i).Lets (asks p) := by
  cases d with
  | none => exact enter_lets s i
  | some ms =>
    unfold entry Spec.reenter; dsimp only
    split
    · split
      · exact enter_lets ..
      · trivial
    · trivial

/-- A call that comes back to the contract enters an open method with the selector of the call. -/
theorem comes_back {s : State} {i : Input} {xs : List Act} {o : Outcome} {a : Ask} {to n : Nat} {args : List Nat} {trust : Trust}
    (h : (entry p (some a.during) s c i).Goes xs o) (seen : (Request.call to n a.sig args trust).seen p = i) : a.enters p ≠ [] := by
  unfold entry Spec.reenter at h
  dsimp only at h
  split at h
  · next w sig vs e =>
    split at h
    · next any =>
      cases e
      cases f : p.methods.find? (·.canonical == sig) with
      | none => rw [f] at any; cases any
      | some m =>
        rw [f] at any
        have name : m.canonical = sig := by simpa using List.find?_some f
        have selector : EVM.methodID sig = EVM.methodID a.sig.canonical := by
          unfold Request.seen Abi.input at seen
          dsimp only at seen
          split at seen
          · cases seen
          split at seen
          · cases seen
          next k found =>
          split at seen
          · cases seen
          cases seen
          unfold Abi.target at found
          split at found
          · cases found
          have same := List.find?_some found
          simp only [decide_eq_true_eq] at same
          rw [same,Abi.read_front]
          exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_eq (EVM.methodID_lt _) (show (2:Nat)^32 = 256^4 by decide))
        refine List.ne_nil_of_mem (a := m) (List.mem_filter.mpr ⟨List.mem_of_find?_eq_some f,?_⟩)
        simp only [Bool.and_eq_true,beq_iff_eq]
        exact ⟨any,by rw [name]; exact selector⟩
    · exact (goes_fail.mp h).elim
  · exact (goes_fail.mp h).elim

private theorem Succeeds.never_itself (never : neverItself p = true) {me now : Nat} {f : Flow} {acts : List Act} {xs : List Entered} {r : Outcome}
    (h : Succeeds p me now f acts xs r) : f.Lets (asks p) → ∀ e ∈ xs, e.ctx.sender ≠ me := by
  induction h using Succeeds.rec (motive_1 := fun q d _ xs _ _ =>
      (∃ a ∈ asks p, d = some a.during ∧ ∃ to n args trust, q = .call to n a.sig args trust) → ∀ e ∈ xs, e.ctx.sender ≠ me) with
  | none => rename_i m; cases m
  | call c i real self time mine goes rest ih more =>
    rename_i here e m
    rcases List.mem_append.mp m with m | m
    · exact ih entry_lets e m
    rcases List.mem_cons.mp m with rfl | m
    · obtain ⟨a,mem,rfl,to,n,args,trust,rfl⟩ := here
      exact fun own => comes_back goes.goes (mine own).2 (List.isEmpty_iff.mp (List.all_eq_true.mp never a mem))
    · exact more here e m
  | done => intro _ e m; cases m
  | shut s a _ ih => exact fun lets => ih (lets.2 _ _)
  | @window q w k acts xs ys r s a _ _ during ih =>
    intro lets e m
    rcases List.mem_append.mp m with m | m
    · obtain ⟨b,mem,open_,q⟩ := lets.1 w rfl
      exact during ⟨b,mem,by rw [open_],q⟩ e m
    · exact ih (lets.2 _ _) e m

end

variable {p : Core.Spec}

/-- **A contract whose source has no call that can come back never is its own caller.** -/
theorem Life.never_itself (never : neverItself p = true) (h : Life p) (n : Nat := 0) : ∀ e ∈ h.entries n, e.ctx.sender ≠ h.me := by
  intro e m
  obtain ⟨c,m,k⟩ := List.mem_flatMap.mp m
  obtain ⟨s,fits⟩ := h.run.fits c (List.mem_of_mem_drop m)
  rcases List.mem_append.mp (show e ∈ c.inside ++ [c.toEntered] from k) with k | k
  · exact fits.goes.never_itself never (enter_lets ..) e k
  · cases List.mem_singleton.mp k; exact fits.stranger

/-- If nobody else acts, every caller is in the group. -/
theorem Life.only_members {h : Life p} {G : Group} {n : Nat} (alone : h.others G n = []) (never : neverItself p = true) :
    ∀ e ∈ h.entries n, e.ctx.sender ∈ h.outside G := by
  intro e m
  simp only [Life.others,List.filter_eq_nil_iff,decide_eq_true_eq,not_and,Classical.not_not] at alone
  exact Classical.byContradiction fun out => h.never_itself never n e m (alone e m out)

end Hence.Core.Spec
