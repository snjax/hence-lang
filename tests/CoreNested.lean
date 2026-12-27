import Hence.Theory

/-! Histories of several contracts exist, also with a call from one to the other. Otherwise theorems about them would say nothing. -/
open Hence.Core
hence_import Counter from "core/theorems/Counter.hence"
hence_import Front from "core/theorems/Front.hence"
hence_together Two with front : Front, store : Counter

theorem closed_goes {p : Spec} {me now : Nat} : ∀ {f : Spec.Flow} {xs : List Spec.Act} {o : Spec.Outcome}, (∀ x ∈ xs, x.left = none) →
    f.Goes xs o → Spec.Succeeds p me now f xs [] o
  | .done _, [], _, _, h => h ▸ .done _
  | .call q w k, x :: xs, o, l, ⟨⟨a,b⟩,h⟩ => by
    have n := l x List.mem_cons_self
    rw [n] at b
    cases w with
    | some => cases b
    | none =>
      obtain ⟨q',r,l',s⟩ := x
      cases n; cases a
      exact .shut s r (closed_goes (fun y m => l y (List.mem_cons_of_mem _ m)) h)
  | .done _, _ :: _, _, _, h | .fail _, _, _, _, h | .stuck, _, _, _, h => by cases h <;> contradiction
  | .call .., [], _, _, h => h.elim

def counted (n : Nat) : Spec.State := fun T ks => if T = "count" ∧ ks = [] then n else 0
def fronted (n : Nat) : Spec.State := fun T ks => if T = "store" ∧ ks = [] then 2 else if T = "seen" ∧ ks = [] then n else 0
def adds : Spec.Signature where
  name := "add"
  inputs := [{ name := "amount", ty := .uint, wire := .uint 256 }]
  outputs := [{ ty := .uint, wire := .uint 256 }]
  «view» := false
def asks : Spec.Act := ⟨.call 2 0 adds [5] .abi,.returned [0],none,fronted 0⟩
/-- Somebody at address 3 calls `push(5)` of `front`, and `front` calls `add(5)` of `store`. -/
def outer : Spec.Call := {ctx := {sender := 3, self := 1}, input := .method "push(uint256)" [5], acts := [asks], result := ⟨fronted 0,[],[]⟩}
def inner : Spec.Call := {ctx := {sender := 1, self := 2}, input := .method "add(uint256)" [5], result := ⟨counted 5,[0],[]⟩}

theorem counted_beyond (n : Nat) : Spec.Beyond Counter.spec.tables .empty (counted n) := by
  intro T ks no
  rw [Counter.tables] at no
  have := no _ List.mem_cons_self
  simp only [Spec.Table.owns,List.length_nil,List.length_eq_zero_iff] at this
  exact ite_eq_right fun e => this ⟨e.1.symm,e.2⟩
theorem fronted_beyond (n : Nat) : Spec.Beyond Front.spec.tables .empty (fronted n) := by
  intro T ks no
  rw [Front.tables] at no
  have a := no _ List.mem_cons_self
  have b := no _ (List.mem_cons_of_mem _ List.mem_cons_self)
  simp only [Spec.Table.owns,List.length_nil,List.length_eq_zero_iff] at a b
  exact (ite_eq_right fun e => a ⟨e.1.symm,e.2⟩).trans (ite_eq_right fun e => b ⟨e.1.symm,e.2⟩)
theorem counter_tidy : Spec.Tidy Counter.spec.tables .empty := Spec.tidy_empty (by rw [Counter.tables]; decide)
theorem front_tidy : Spec.Tidy Front.spec.tables .empty := Spec.tidy_empty (by rw [Front.tables]; decide)

theorem inner_fits : inner.Fits Counter.spec 2 (counted 0) := by
  refine ⟨by constructor <;> decide,rfl,by decide,closed_goes nofun ?_⟩
  refine (Counter.add_iff _ _ _ _ _ _ ((counted_beyond 0).tidy Counter.names counter_tidy) ((counted_beyond 0).symm.trans (counted_beyond 5))).mpr ?_
  simp [Counter.add,Counter.view,Counter.Valid,counted,inner]
theorem outer_fits : outer.Fits Front.spec 1 (fronted 0) := by
  refine ⟨by constructor <;> decide,rfl,by decide,closed_goes (by simp [outer,asks]) ?_⟩
  refine (Front.push_iff _ _ _ _ _ _ ((fronted_beyond 0).tidy Front.names front_tidy) (.refl _ _) (by simp [Spec.Far,outer,asks])).mpr ?_
  simp [Front.push,Front.view,Front.Valid,fronted,outer,asks,adds,Spec.Asks,Spec.Act.seen,eq_comm]
  exact ⟨_,_,⟨rfl,rfl⟩,0,by decide,rfl,rfl,rfl⟩

def counterLife : Spec.Life Counter.spec where
  me := 2
  creator := {sender := 3, self := 2}
  args := []
  first := ⟨counted 0,[],[]⟩
  born := ⟨by constructor <;> decide,rfl,by native_decide,(Counter.create_iff _ _ _ counter_tidy (counted_beyond 0)).mpr
    (by simp [Counter.create,Counter.view,Counter.Valid,counted])⟩
  calls := []
  state := counted 0
  run := .nil _
  ordered := by simp [Spec.Forward]
def frontLife : Spec.Life Front.spec where
  me := 1
  creator := {sender := 3, self := 1}
  args := [2]
  first := ⟨fronted 0,[],[]⟩
  born := ⟨by constructor <;> decide,rfl,by native_decide,(Front.create_iff _ _ _ _ front_tidy (fronted_beyond 0)).mpr
    (by simp [Front.create,Front.view,Front.Valid,fronted])⟩
  calls := []
  state := fronted 0
  run := .nil _
  ordered := by simp [Spec.Forward]

/-- The state of both: what `front` has seen and what `store` has counted. -/
def both (n m : Nat) : Two.Who → Spec.State
  | .front => fronted n
  | .store => counted m

def nested : Two where
  birth := fun | .front => ⟨frontLife,rfl⟩ | .store => ⟨counterLife,rfl⟩
  apart := by rintro (_ | _) (_ | _) h <;> first | rfl | cases h
  calls := [(.store,inner),(.front,outer)]
  state := both 0 5
  ordered := by decide
  created := by decide
  turns := by
    let me : Two.Who → Nat := fun | .front => 1 | .store => 2
    have first : Spec.Turns Two.specs me [1,2] [Two.Who.front] (both 0 0) [(Two.Who.store,inner)] [(Two.Who.store,inner)] (both 0 5) := by
      refine .cons (them := [1,2]) (busy := [Two.Who.front]) (me := me) (inner := []) Two.Who.store inner (fun twice => (twice (by decide)).elim) inner_fits rfl (fun _ => ⟨Two.Who.front,rfl,rfl⟩) (.nil _) nofun (by simpa [Spec.Matched,inner] using Spec.Paired.nil) ?_
      have : (fun j => if j = Two.Who.store then inner.result.state else both 0 0 j) = both 0 5 := by funext j; cases j <;> rfl
      rw [this]; exact .nil _
    have all : Spec.Turns Two.specs me [1,2] [] (both 0 0) [(Two.Who.store,inner),(Two.Who.front,outer)] [(Two.Who.front,outer)] (both 0 5) := by
      refine .cons (them := [1,2]) (busy := []) (me := me) (inner := [(Two.Who.store,inner)]) Two.Who.front outer (fun twice => (twice (by decide)).elim) outer_fits rfl (by decide) first (by simp [inner,outer]) ?_ ?_
      · have called : (Spec.Request.call 2 0 adds [5] .abi).seen Counter.spec = .method "add(uint256)" [5] := by native_decide
        have both_ : Spec.Paired Two.specs [asks] [(Two.Who.store,inner)] := .call ⟨rfl,rfl,called,rfl⟩ .nil
        simpa [Spec.Matched,outer,inner,asks,me,Spec.Request.to] using both_
      · have : (fun j => if j = Two.Who.front then outer.result.state else both 0 5 j) = both 0 5 := by funext j; cases j <;> rfl
        rw [this]; exact .nil _
    have e : (fun i => ((match i with | .front => ⟨frontLife,rfl⟩ | .store => ⟨counterLife,rfl⟩ : {l : Spec.Life (Two.specs i) // l.calls = []})).1.me) = me := by
      funext i; cases i <;> rfl
    have f : (fun i => ((match i with | .front => ⟨frontLife,rfl⟩ | .store => ⟨counterLife,rfl⟩ : {l : Spec.Life (Two.specs i) // l.calls = []})).1.first.state) = both 0 0 := by
      funext i; cases i <;> rfl
    refine ⟨[(.front,outer)],?_⟩
    first | (rw [e,f]; exact all) | (simp only [e,f]; exact all)

/-- Each contract has its own part of it, and the caller of `store` is `front`. -/
example : nested.front.calls = [outer] ∧ nested.store.calls = [inner] ∧ nested.store.now.count = 5 := by
  refine ⟨rfl,rfl,?_⟩
  show counted 5 "count" [] = 5
  rfl
/-- For a group with the address 1 the call of `front` counts neither for the group nor for the others. -/
example : nested.others [3] = [] := by native_decide
example : (nested.others []).length = 1 := by native_decide
