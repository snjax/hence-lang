import Hence.Core.Spec.Meaning

/-!
Fields that only count. Nothing in a specification bounds the number of calls,
so a field that every call can raise by one has no limit of its own. But it
stays below any number that the history of the contract is too short to reach.
Here a specification gets the list of its counters, each with the most that one
entry can add.
-/
namespace Hence.Core
namespace Spec
variable {p : Spec} {T : String}

/-- A bound that can be read off the expression and holds in every state. -/
def Expr.most : Expr → Option Nat
  | .lit n => some n
  | .op .add x y => do return (← x.most) + (← y.most)
  | .ite _ x y => do return max (← x.most) (← y.most)
  | _ => none

/-- The most that a step adds to one entry of `T`. An assignment and an unknown have no such bound. -/
def Step.raise (T : String) : Step → Option Nat
  | .write t _ change => if t = T then match change with
      | .add e => e.most
      | .sub _ => some 0
      | .set _ | .solve _ => none
    else some 0
  | _ => some 0

def Body.raise (T : String) : Body → Option Nat
  | .stop | .ret _ => some 0
  | .step _ _ s rest => do return (← s.raise T) + (← rest.raise T)
  | .branch _ _ yes no rest => do return max (← yes.raise T) (← no.raise T) + (← rest.raise T)
  | .inline _ _ _ _ body rest => do return (← body.raise T) + (← rest.raise T)

/-- Every state that the flow commits exceeds the one before by at most `c` in each entry of `T`.
    After a call with a window, the bound that is left counts from the state found then. -/
def Flow.Raises (T : String) : Flow → Nat → State → Prop
  | .done r, c, s => ∀ ks, r.state T ks ≤ s T ks + c
  | .fail _, _, _ | .stuck, _, _ => True
  | .call _ none k, c, s => ∀ t r, (k t r).Raises T c s
  | .call _ (some w) k, c, s => ∃ a ≤ c, (∀ ks, w.state T ks ≤ s T ks + a) ∧ ∀ t r, (k t r).Raises T (c-a) t

theorem Flow.Raises.mono {f : Flow} {c c' : Nat} {s : State} (h : f.Raises T c s) (le : c ≤ c') :
    f.Raises T c' s := by
  induction f generalizing c c' s with
  | done r => exact fun ks => Nat.le_trans (h ks) (by omega)
  | fail | stuck => trivial
  | call q w k ih => cases w with
    | none => exact fun t r => ih t r (h t r) le
    | some w =>
      obtain ⟨a,small,now,later⟩ := h
      exact ⟨a,by omega,now,fun t r => ih t r (later t r) (by omega)⟩

/-! ### The updates collected so far -/

/-- The collected updates add at most `a` to each entry of `T` and do nothing else to it but debits. -/
def Slow (T : String) (us : List Update) (a : Nat) : Prop :=
  ∀ ks, assigned (deltas us T ks) = [] ∧ solved (deltas us T ks) = false ∧ credits (deltas us T ks) ≤ a

private theorem Slow.nil : Slow T [] 0 := fun _ => ⟨rfl,rfl,Nat.le_refl _⟩

private theorem Slow.mono {us : List Update} {a b : Nat} (h : Slow T us a) (le : a ≤ b) : Slow T us b :=
  fun ks => ⟨(h ks).1,(h ks).2.1,Nat.le_trans (h ks).2.2 le⟩

private theorem deltas_snoc (us : List Update) (u : Update) (ks : List Nat) :
    deltas (us ++ [u]) T ks = deltas us T ks ++ if u.table = T ∧ u.keys = ks then [u.delta] else [] := by
  by_cases h : u.table = T ∧ u.keys = ks
  · simp [deltas,h]
  · have : (u.table == T && u.keys == ks) = false := by simpa using h
    simp [deltas,this,h]

private theorem Slow.other {us : List Update} {a : Nat} {u : Update} (h : Slow T us a) (ne : u.table ≠ T) :
    Slow T (us ++ [u]) a := fun ks => by
  rw [deltas_snoc]; simpa [ne] using h ks

private theorem Slow.credit {us : List Update} {a n m : Nat} {t : String} {ks : List Nat} (h : Slow T us a)
    (le : n ≤ m) : Slow T (us ++ [⟨t,ks,.add n⟩]) (a+m) := fun at' => by
  obtain ⟨x,y,z⟩ := h at'
  rw [deltas_snoc]
  split
  · simp only [assigned,solved,credits] at x y z ⊢
    simp [x,y]; omega
  · simpa using ⟨x,y,by omega⟩

private theorem Slow.debit {us : List Update} {a n : Nat} {t : String} {ks : List Nat} (h : Slow T us a) :
    Slow T (us ++ [⟨t,ks,.sub n⟩]) a := fun at' => by
  obtain ⟨x,y,z⟩ := h at'
  rw [deltas_snoc]
  split
  · simp only [assigned,solved,credits] at x y z ⊢
    simp [x,y]; omega
  · simpa using ⟨x,y,z⟩

/-- Whatever a commit chooses for unknown values elsewhere, a counter changes as written. -/
private theorem commit_changes {first : Bool} {s t : State} {us : List Update}
    (h : commit p first s us = .ok t) : t = s ∧ us = [] ∨ Changes us s t := by
  unfold commit at h
  split at h
  · next e => cases h; exact .inl ⟨rfl,e.1⟩
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · split at h
    · next e => cases h; exact .inr e.choose_spec.1.1
    · split at h <;> cases h
  · dsimp only at h
    split at h
    · cases h
    · split at h
      · next e => cases h; exact .inr e.1
      · cases h

private theorem Slow.commit {first : Bool} {s t : State} {us : List Update} {a : Nat} (h : Slow T us a)
    (ok : commit p first s us = .ok t) (ks : List Nat) : t T ks ≤ s T ks + a := by
  rcases commit_changes ok with ⟨rfl,_⟩ | change
  · omega
  · obtain ⟨x,y,z⟩ := h ks
    have := change T ks
    simp only [y,Bool.false_eq_true,ite_false,result,x] at this
    omega

/-! ### One entry -/

theorem Expr.most_le {s : State} {c : Ctx} {env : List Nat} : ∀ (e : Expr) {m n : Nat},
    e.most = some m → e.eval s c env = some n → n ≤ m := by
  intro e
  induction e using Expr.most.induct with
  | case1 k => intro m n hm hn; cases hm; cases hn; exact Nat.le_refl _
  | case2 x y ihx ihy =>
    intro m n hm hn
    simp only [Expr.most,Option.bind_eq_bind,Option.pure_def,Option.bind_eq_some_iff,Option.some.injEq] at hm
    obtain ⟨a,ha,b,hb,rfl⟩ := hm
    simp only [Expr.eval,Option.bind_eq_bind,Option.bind_eq_some_iff,Op.apply,Option.some.injEq] at hn
    obtain ⟨u,hu,v,hv,rfl⟩ := hn
    exact Nat.add_le_add (ihx ha hu) (ihy hb hv)
  | case3 q x y ihx ihy =>
    intro m n hm hn
    simp only [Expr.most,Option.bind_eq_bind,Option.pure_def,Option.bind_eq_some_iff,Option.some.injEq] at hm
    obtain ⟨a,ha,b,hb,rfl⟩ := hm
    simp only [Expr.eval,Option.bind_eq_bind,Option.bind_eq_some_iff] at hn
    obtain ⟨u,_,hn⟩ := hn
    split at hn
    · exact Nat.le_trans (ihy hb hn) (Nat.le_max_right _ _)
    · exact Nat.le_trans (ihx ha hn) (Nat.le_max_left _ _)
  | case4 e h1 h2 h3 =>
    intro m n hm _
    unfold Expr.most at hm
    split at hm
    · exact absurd rfl (h1 _)
    · exact absurd rfl (h2 _ _)
    · exact absurd rfl (h3 _ _ _)
    · cases hm

/-- What follows a frame whose updates add `a` can add `rest` more. -/
private def Leaves (T : String) (rest : Nat) (next : Frame → Flow) : Prop :=
  ∀ g a, Slow T g.updates a → (next g).Raises T (a+rest) g.state

private theorem Step.run_raises {first : Bool} {c : Ctx} {next : Frame → Flow} {rest : Nat}
    (after : Leaves T rest next) (s : Step) {m : Nat} (known : s.raise T = some m) (f : Frame) {a : Nat}
    (slow : Slow T f.updates a) : (s.run p first c f next).Raises T (a+m+rest) f.state := by
  cases s with
  | write t keys change =>
    simp only [Step.run]
    split
    · next ks d _ hd =>
      refine after {f with updates := f.updates ++ [⟨t,ks,d⟩]} (a+m) ?_
      simp only [Step.raise] at known
      split at known
      · split at known
        · next e =>
          cases hn : f.eval c e with
          | none => simp [Change.eval,hn] at hd
          | some n =>
            simp only [Change.eval,hn,Option.map_eq_map,Option.map_some,Option.some.injEq] at hd
            exact hd ▸ slow.credit (Expr.most_le e known hn)
        · next e =>
          cases known
          cases hn : f.eval c e with
          | none => simp [Change.eval,hn] at hd
          | some n =>
            simp only [Change.eval,hn,Option.map_eq_map,Option.map_some,Option.some.injEq] at hd
            exact hd ▸ slow.debit
        · cases known
        · cases known
      · next ne => cases known; exact slow.other ne
    · trivial
  | bind e =>
    cases known; simp only [Step.run]
    split
    · exact after _ a slow
    · trivial
  | choose k test =>
    cases known; simp only [Step.run]
    split
    · exact after _ a slow
    · split <;> trivial
  | require test why =>
    cases known; simp only [Step.run]
    split
    · trivial
    · trivial
    · exact after f a slow
  | emit event es =>
    cases known; simp only [Step.run]
    split
    · split
      · exact after {f with logs := _} a slow
      · trivial
    · trivial
  | call target sig es value trust during why =>
    cases known; simp only [Step.run]
    split
    · split
      · trivial
      · split
        · intro t r
          cases r with
          | failed => trivial
          | returned rs =>
            dsimp only
            split
            · exact after (f.bind rs) a slow
            · trivial
        · split
          · next t ok =>
            refine ⟨a,by omega,slow.commit ok,fun u r => ?_⟩
            cases r with
            | failed => trivial
            | returned rs =>
              dsimp only
              split
              · exact (after (({f with state := u, updates := []} : Frame).bind rs) 0 .nil).mono (by omega)
              · trivial
          · trivial
          · trivial
    · trivial
  | send target value during why =>
    cases known; simp only [Step.run]
    split
    · split
      · trivial
      · split
        · intro t r
          cases r with
          | failed => trivial
          | returned rs => exact after f a slow
        · split
          · next t ok =>
            refine ⟨a,by omega,slow.commit ok,fun u r => ?_⟩
            cases r with
            | failed => trivial
            | returned rs => exact (after {f with state := u, updates := []} 0 .nil).mono (by omega)
          · trivial
          · trivial
    · trivial
  | create name inputs es value why =>
    cases known; simp only [Step.run]
    split
    · split
      · trivial
      · intro t r
        dsimp only
        split
        · split
          · exact after (f.bind [_]) a slow
          · trivial
        · trivial
    · trivial

private theorem Body.run_raises {first : Bool} {c : Ctx} : ∀ (b : Body) {m rest : Nat} {back : List Nat → Frame → Flow}
    {next : Frame → Flow} (_ : b.raise T = some m) (_ : ∀ vs, Leaves T rest (back vs)) (_ : Leaves T rest next),
    Leaves T (m+rest) fun f => b.run p first c f back next
  | .stop, _, _, _, _, known, _, fall => by
    cases known
    exact fun g a slow => (fall g a slow).mono (by omega)
  | .ret es, _, _, _, _, known, back, _ => by
    cases known
    intro g a slow
    simp only [Body.run]
    split
    · exact (back _ g a slow).mono (by omega)
    · trivial
  | .step _ _ s b, _, rest, _, _, known, back, fall => by
    simp only [Body.raise,Option.bind_eq_bind,Option.pure_def,Option.bind_eq_some_iff,Option.some.injEq] at known
    obtain ⟨x,hx,y,hy,rfl⟩ := known
    intro g a slow
    exact (Step.run_raises (Body.run_raises b hy back fall) s hx g slow).mono (by omega)
  | .branch _ test yes no b, _, rest, _, _, known, back, fall => by
    simp only [Body.raise,Option.bind_eq_bind,Option.pure_def,Option.bind_eq_some_iff,Option.some.injEq] at known
    obtain ⟨x,hx,y,hy,z,hz,rfl⟩ := known
    intro g a slow
    have back' : ∀ vs, Leaves T (z+rest) _ := fun vs g a slow => (back vs g a slow).mono (by omega)
    have join : Leaves T (z+rest) fun h : Frame => b.run p first c {h with env := g.env} _ _ :=
      fun h a slow => Body.run_raises b hz back fall {h with env := g.env} a slow
    have := Nat.le_max_left x y
    have := Nat.le_max_right x y
    simp only [Body.run]
    split
    · trivial
    · exact (Body.run_raises no hy back' join g a slow).mono (by omega)
    · exact (Body.run_raises yes hx back' join g a slow).mono (by omega)
  | .inline _ _ _ args body b, _, rest, _, _, known, back, fall => by
    simp only [Body.raise,Option.bind_eq_bind,Option.pure_def,Option.bind_eq_some_iff,Option.some.injEq] at known
    obtain ⟨x,hx,z,hz,rfl⟩ := known
    intro g a slow
    have after : ∀ vs, Leaves T (z+rest) fun h : Frame => b.run p first c {h with env := g.env ++ vs} _ _ :=
      fun vs h a slow => Body.run_raises b hz back fall {h with env := g.env ++ vs} a slow
    simp only [Body.run]
    split
    · trivial
    · next vs _ => exact (Body.run_raises body hx after (after []) {g with env := vs} a slow).mono (by omega)

private theorem finish_raises {first : Bool} {outputs : List Slot} {vs : List Nat} :
    Leaves T 0 (finish p first outputs vs) := by
  intro g a slow
  unfold finish
  split
  · trivial
  · split
    · next ok => exact slow.commit ok
    · trivial
    · trivial

theorem Method.flow_raises {first : Bool} {m : Method} {n : Nat} (known : m.body.raise T = some n)
    (s : State) (c : Ctx) (args : List Nat) : (m.flow p first s c args).Raises T n s := by
  unfold Method.flow
  split
  · trivial
  split
  · trivial
  · exact (Body.run_raises m.body known (fun _ => finish_raises) finish_raises {state := s, env := args} 0 .nil).mono
      (by omega)

end Spec

/-- The code that a transaction or another contract can start. -/
def Spec.entries (p : Spec) : List Spec.Method := p.creation :: p.methods ++ p.receive.toList

/-- The tables that only count, with the most that one entry can add to one of their values. -/
def Spec.counters (p : Spec) : List (String × Nat) := p.tables.filterMap fun t => do
  let ns ← p.entries.mapM (·.body.raise t.name)
  if ns.sum = 0 then none else some (t.name,ns.foldl max 0)

namespace Spec
variable {p : Spec} {T : String} {n : Nat}

private theorem le_foldl_max : ∀ (ns : List Nat) (a : Nat), a ≤ ns.foldl max a ∧ ∀ m ∈ ns, m ≤ ns.foldl max a
  | [], a => ⟨Nat.le_refl a,by simp⟩
  | n :: ns, a => by
    obtain ⟨x,y⟩ := le_foldl_max ns (max a n)
    refine ⟨Nat.le_trans (Nat.le_max_left a n) x,fun m hm => ?_⟩
    rcases List.mem_cons.mp hm with rfl | hm
    · exact Nat.le_trans (Nat.le_max_right a m) x
    · exact y m hm

private theorem mapM_mem {α β} {f : α → Option β} : ∀ {xs : List α} {ys : List β}, xs.mapM f = some ys →
    ∀ x ∈ xs, ∃ y ∈ ys, f x = some y
  | [], _, _, _, m => by cases m
  | a :: xs, ys, h, x, m => by
    simp only [List.mapM_cons,Option.bind_eq_bind,Option.pure_def,Option.bind_eq_some_iff,Option.some.injEq] at h
    obtain ⟨z,ez,zs,es,rfl⟩ := h
    rcases List.mem_cons.mp m with rfl | m
    · exact ⟨z,List.mem_cons_self,ez⟩
    · obtain ⟨y,hy,e⟩ := mapM_mem es x m
      exact ⟨y,List.mem_cons_of_mem _ hy,e⟩

private theorem counters_raise (h : (T,n) ∈ p.counters) {m : Method} (hm : m ∈ p.entries) :
    ∃ k ≤ n, m.body.raise T = some k := by
  obtain ⟨t,_,h⟩ := List.mem_filterMap.mp h
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at h
  obtain ⟨ns,e,h⟩ := h
  split at h
  · cases h
  · cases h
    obtain ⟨k,hk,ek⟩ := mapM_mem e m hm
    exact ⟨k,(le_foldl_max ns 0).2 k hk,ek⟩

/-- A call raises a counter by at most its step, whatever other contracts do during the call. -/
theorem enter_raises (h : (T,n) ∈ p.counters) (s : State) (c : Ctx) (i : Input) :
    (p.enter s c i).Raises T n s := by
  have use {m : Method} (hm : m ∈ p.entries) (args : List Nat) : (m.flow p false s c args).Raises T n s := by
    obtain ⟨k,le,known⟩ := counters_raise h hm
    exact (Method.flow_raises known s c args).mono le
  cases i with
  | invalid => trivial
  | plain =>
    simp only [Spec.enter]
    split
    · next m e => exact use (by simp [Spec.entries,e]) []
    · trivial
  | method sig args =>
    simp only [Spec.enter]
    split
    · next m e => exact use (by simp [Spec.entries,List.mem_of_find?_eq_some e]) args
    · trivial

theorem reenter_raises (h : (T,n) ∈ p.counters) (w : Option Window) (s : State) (c : Ctx) (i : Input) :
    (p.reenter w s c i).Raises T n s := by
  unfold Spec.reenter
  split
  · split
    · exact enter_raises h s c _
    · trivial
  · trivial

theorem create_raises (h : (T,n) ∈ p.counters) (c : Ctx) (args : List Nat) :
    (p.create c args).Raises T n .empty := by
  obtain ⟨k,le,known⟩ := counters_raise h (m := p.creation) (by simp [Spec.entries])
  exact (Method.flow_raises known .empty c args).mono le

end Hence.Core.Spec
