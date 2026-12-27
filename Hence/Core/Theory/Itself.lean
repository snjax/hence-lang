import Hence.Core.Theory.Asks
import Hence.Core.Theory.Words

/-!
Can a contract call itself? Its source tells: such a call comes back only if the method that it asks for is open meanwhile, so it stands in the
`during` of this very call. A payment comes back through `receive`. Where no call and no payment is like this, no entry of any life has the
contract as its caller (`Life.never_itself`).
-/
namespace Hence.Core.Spec

/- A selector is a concrete Keccak hash. Nothing here depends on its value. -/
attribute [local irreducible] EVM.methodID

/-- `receive`, if this `during` opens it. -/
def taken (p : Core.Spec) (during : List String) : List Method := p.receive.toList.filter fun m => during.contains m.name

/-- The methods of `p` that this call enters if it goes to `p` itself. The selector counts, as on the chain, and not the name. With
`receive any()` a selector that no method has enters `receive`. -/
def Ask.enters (p : Core.Spec) (a : Ask) : List Method :=
  p.methods.filter (fun m => a.during.contains m.name && EVM.methodID m.canonical == EVM.methodID a.sig.canonical) ++
    if p.any then p.taken a.during else []

/-- The methods of `p` that answer this static call if it goes to `p` itself. On the chain a view answers while `p` waits, and so can any other
    method that writes nothing on its way, whatever the source calls it. A common history has no such call, since the caller of an entry is never
    the contract itself (`Call.Fits.stranger`). -/
def Ask.reads (p : Core.Spec) (a : Ask) : List Method :=
  p.methods.filter fun m => a.sig.view && EVM.methodID m.canonical == EVM.methodID a.sig.canonical

/-- Computed from the source: no call and no payment of `p` can come back to `p`. -/
def neverItself (p : Core.Spec) : Bool := (asks p).all (fun a => (a.enters p).isEmpty) && (payments p).all fun x => (p.taken x.2).isEmpty

/-- Every window of the flow belongs to one of these calls or payments, and opens what its `during` says. -/
def Flow.Lets (as : List Ask) (ps : List (Nat × List String)) : Flow → Prop
  | .done _ | .fail _ | .stuck => True
  | .call q w k => (∀ v, w = some v → (∃ a ∈ as, v.methods = a.during ∧ ∃ to n args trust, q = .call to n a.sig args trust) ∨
      ∃ x ∈ ps, v.methods = x.2 ∧ ∃ to n g, q = .send to n g) ∧ ∀ s a, (k s a).Lets as ps

section
variable {p : Core.Spec} {c : Ctx} {first : Bool} {as : List Ask} {ps : List (Nat × List String)}

private theorem finish_lets {outs : List Slot} {vs : List Nat} {f : Frame} : (finish p first outs vs f).Lets as ps := by
  unfold finish
  split
  · trivial
  · split <;> trivial

private theorem step_lets {f : Frame} {next : Frame → Flow} {line : Nat} (st : Step) (sub : st.requests line ⊆ as) (sent : st.payments line ⊆ ps)
    (ok : ∀ g, (next g).Lets as ps) : (st.run p first c f next).Lets as ps := by
  cases st with
  | call target sig _ _ _ during _ =>
    have mem := sub (List.mem_singleton.mpr rfl)
    unfold Step.run
    dsimp only
    repeat' first
      | trivial
      | exact ok _
      | (refine ⟨(by intro v e; cases e; exact .inl ⟨_,mem,rfl,_,_,_,_,rfl⟩),fun s a => ?_⟩; dsimp only)
      | (refine ⟨(by intro v e; cases e),fun s a => ?_⟩; dsimp only)
      | split
  | send _ _ _ during _ =>
    have mem := sent (List.mem_singleton.mpr rfl)
    unfold Step.run
    dsimp only
    repeat' first
      | trivial
      | exact ok _
      | (refine ⟨(by intro v e; cases e; exact .inr ⟨_,mem,rfl,_,_,_,rfl⟩),fun s a => ?_⟩; dsimp only)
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

private theorem body_lets (body : Body) : body.requests ⊆ as → body.payments ⊆ ps → ∀ {f : Frame} {back : List Nat → Frame → Flow} {next : Frame → Flow},
    (∀ vs g, (back vs g).Lets as ps) → (∀ g, (next g).Lets as ps) → (body.run p first c f back next).Lets as ps := by
  induction body with
  | stop => intro _ _ f back next _ hn; exact hn _
  | ret es => intro _ _ f back next hb _; rw [Body.run]; split; exact hb _ _; trivial
  | step _ _ st rest ih =>
    intro sub sent f back next hb hn
    have ⟨one,more⟩ := List.append_subset.mp sub
    have ⟨pay,pays⟩ := List.append_subset.mp sent
    rw [Body.run]; exact step_lets st one pay fun g => ih more pays hb hn
  | branch _ test yes no rest iy ino ir =>
    intro sub sent f back next hb hn
    have ⟨two,more⟩ := List.append_subset.mp sub
    have ⟨y,n⟩ := List.append_subset.mp two
    have ⟨both,pays⟩ := List.append_subset.mp sent
    have ⟨y',n'⟩ := List.append_subset.mp both
    rw [Body.run]
    split
    · trivial
    · exact ino n n' hb fun g => ir more pays hb hn
    · exact iy y y' hb fun g => ir more pays hb hn
  | inline _ _ _ args body rest ib ir =>
    intro sub sent f back next hb hn
    have ⟨one,more⟩ := List.append_subset.mp sub
    have ⟨pay,pays⟩ := List.append_subset.mp sent
    rw [Body.run]
    split
    · trivial
    · exact ib one pay (fun vs g => ir more pays hb hn) fun g => ir more pays hb hn

theorem enter_lets (s : State) (i : Input) : (p.enter s c i).Lets (asks p) (payments p) := by
  have flow (m : Method) (mem : m ∈ p.methods ++ p.receive.toList) (args : List Nat) : (m.flow p false s c args).Lets (asks p) (payments p) := by
    unfold Method.flow
    split
    · trivial
    split
    · trivial
    exact body_lets m.body (fun _ h => List.mem_flatMap.mpr ⟨m,mem,h⟩) (fun _ h => List.mem_flatMap.mpr ⟨m,mem,h⟩) (fun _ _ => finish_lets) fun _ => finish_lets
  unfold Spec.enter
  split
  · trivial
  · split
    next m e => exact flow m (by simp [e]) _
    · trivial
  · split
    next m e => exact flow m (by simp [List.mem_of_find?_eq_some e]) _
    · trivial

theorem entry_lets {d : Doors} {s : State} {i : Input} : (entry p d s c i).Lets (asks p) (payments p) := by
  cases d with
  | none => exact enter_lets s i
  | some ms =>
    unfold entry Spec.reenter; dsimp only
    split
    · exact enter_lets ..
    · trivial

/-- Whatever comes back to the contract enters an open method, the one that the calldata names. -/
private theorem reentered {s : State} {i : Input} {ms : List String} {xs : List Act} {o : Outcome} (h : (entry p (some ms) s c i).Goes xs o) :
    ∃ m, p.found i = some m ∧ ms.contains m.name = true := by
  unfold entry Spec.reenter at h
  dsimp only at h
  split at h
  · next any =>
    cases f : p.found i with
    | none => rw [f] at any; cases any
    | some m => rw [f] at any; exact ⟨m,rfl,any⟩
  · exact (goes_fail.mp h).elim

/-- A payment comes back through `receive`. -/
theorem pays_back {s : State} {i : Input} {xs : List Act} {o : Outcome} {during : List String} {to n : Nat} {g : Option Nat}
    (h : (entry p (some during) s c i).Goes xs o) (seen : (Request.send to n g).seen p = i) : p.taken during ≠ [] := by
  obtain ⟨m,found,any⟩ := reentered h
  cases seen
  exact List.ne_nil_of_mem (a := m) (List.mem_filter.mpr ⟨Option.mem_toList.mpr found,any⟩)

/-- A call that comes back to the contract enters an open method with the selector of the call, or `receive any()`. -/
theorem comes_back {s : State} {i : Input} {xs : List Act} {o : Outcome} {a : Ask} {to n : Nat} {args : List Nat} {trust : Trust}
    (h : (entry p (some a.during) s c i).Goes xs o) (seen : (Request.call to n a.sig args trust).seen p = i) : a.enters p ≠ [] := by
  obtain ⟨m,found,any⟩ := reentered h
  unfold Request.seen Abi.input at seen
  dsimp only at seen
  split at seen
  · next e =>
    have := congrArg List.length e
    rw [List.length_append,EVM.write_length] at this
    exact absurd this (by simp)
  split at seen
  · split at seen
    · next some_ =>
      cases seen
      have all : p.any = true := by
        unfold Spec.receiver at some_
        split at some_
        · assumption
        · cases some_
      refine List.ne_nil_of_mem (a := m) (List.mem_append_right _ ?_)
      rw [all]
      exact List.mem_filter.mpr ⟨Option.mem_toList.mpr found,any⟩
    · cases seen; cases found
  next k named =>
  split at seen
  · cases seen; cases found
  cases seen
  have found : p.methods.find? (·.canonical == k.canonical) = some m := found
  have name : m.canonical = k.canonical := by simpa using List.find?_some found
  have selector : EVM.methodID k.canonical = EVM.methodID a.sig.canonical := by
    unfold Abi.target at named
    split at named
    · cases named
    have same := List.find?_some named
    simp only [decide_eq_true_eq] at same
    rw [same,Abi.read_front]
    exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_eq (EVM.methodID_lt _) (show (2:Nat)^32 = 256^4 by decide))
  refine List.ne_nil_of_mem (a := m) (List.mem_append_left _ (List.mem_filter.mpr ⟨List.mem_of_find?_eq_some found,?_⟩))
  simp only [Bool.and_eq_true,beq_iff_eq]
  exact ⟨any,by rw [name]; exact selector⟩

private theorem Succeeds.never_itself (never : neverItself p = true) {me now : Nat} {f : Flow} {acts : List Act} {xs : List Entered} {r : Outcome}
    (h : Succeeds p me now f acts xs r) : f.Lets (asks p) (payments p) → ∀ e ∈ xs, e.ctx.sender ≠ me := by
  have ⟨calls,sent⟩ := Bool.and_eq_true_iff.mp never
  induction h using Succeeds.rec (motive_1 := fun q d _ xs _ _ =>
      (∃ a ∈ asks p, d = some a.during ∧ ∃ to n args trust, q = .call to n a.sig args trust) ∨
        (∃ x ∈ payments p, d = some x.2 ∧ ∃ to n g, q = .send to n g) → ∀ e ∈ xs, e.ctx.sender ≠ me) with
  | none => rename_i m; cases m
  | call c i real self time mine goes rest ih more =>
    rename_i here e m
    rcases List.mem_append.mp m with m | m
    · exact ih entry_lets e m
    rcases List.mem_cons.mp m with rfl | m
    · rcases here with ⟨a,mem,rfl,to,n,args,trust,rfl⟩ | ⟨x,mem,rfl,to,n,g,rfl⟩
      · exact fun own => comes_back goes.goes (mine own).2 (List.isEmpty_iff.mp (List.all_eq_true.mp calls a mem))
      · exact fun own => pays_back goes.goes (mine own).2 (List.isEmpty_iff.mp (List.all_eq_true.mp sent x mem))
    · exact more here e m
  | done => intro _ e m; cases m
  | shut s a _ ih => exact fun lets => ih (lets.2 _ _)
  | @window q w k acts xs ys r s a _ _ during ih =>
    intro lets e m
    rcases List.mem_append.mp m with m | m
    · rcases lets.1 w rfl with ⟨b,mem,open_,q⟩ | ⟨b,mem,open_,q⟩
      · exact during (.inl ⟨b,mem,by rw [open_],q⟩) e m
      · exact during (.inr ⟨b,mem,by rw [open_],q⟩) e m
    · exact ih (lets.2 _ _) e m

end

variable {p : Core.Spec}

/-- **A contract whose source has no call and no payment that can come back never is its own caller.** -/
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
