import Hence.Core.Sound.Deeds
import Hence.Core.Sound.History

/-! The guarantee for a random hash.

Whatever the adversary does, its game is a history. Every question is either one
of its own queries or was paid for with gas by one of our contracts. So the
birthday bound limits how likely two of the hashed inputs collide. -/

namespace Hence.Core.Storage.Game
open EVM (Bytes Hash)

theorem counted_run {α : Type u} (H : Hash) (g : Game α) :
    g.counted.eval H = (g.eval H,(g.asked H).length) ∧ g.counted.asked H = g.asked H := by
  induction g with
  | done => exact ⟨rfl,rfl⟩
  | ask p next ih =>
    have ⟨value,same⟩ := ih (H.word p)
    constructor
    · change ((next (H.word p)).counted.bind _).eval H = _
      rw [eval_bind,value]; rfl
    · change p :: ((next (H.word p)).counted.bind _).asked H = _
      rw [asked_bind,same,value]
      exact congrArg (p :: ·) (List.append_nil _)

end Hence.Core.Storage.Game

namespace Hence.Core.Open
open EVM (Bytes Hash modulus)
open World hiding Bytes
open World.Calls World.Execution Storage Sound

section
variable [H : Hash] {p q : Process}

/-- `construct_count` with the public name of what is left. -/
private theorem constructor_priced {c : Bytes} {i : EVM.Input} {e : EVM.Storage.Env} {entry s : EVM.Storage.State}
    {fuel gas : Nat} {f : EVM.Frame} : 30 * ((construct c i e entry fuel gas f s).asked H).length +
      remaining ((construct c i e entry fuel gas f s).eval H) ≤ gas + 30 := by
  have := construct_count (code := c) (i := i) (e := e) entry fuel gas f s
  revert this
  generalize (construct c i e entry fuel gas f s).eval H = out
  obtain ⟨res,post⟩ := out
  cases res <;> exact id

private theorem create_priced {value off size : Nat} {rest : List Nat}
    (h : LocalCreate.create p value off size rest = .next q) :
    30 * ((createStep p value off size rest).asked H).length + q.env.gas ≤ p.env.gas := by
  unfold LocalCreate.create at h
  unfold createStep
  dsimp only at h ⊢
  have dear : 32000 ≤ LocalCreate.cost p.cpu.memory off size := by unfold LocalCreate.cost; omega
  split at h
  · contradiction
  next stop =>
  rw [ite_eq_right stop]
  split at h
  next busy =>
    rw [ite_eq_left busy]; cases h
    change 30 * 0 + (p.env.gas - _ - _ + _) ≤ _
    omega
  next busy =>
  rw [ite_eq_right busy]
  split at h
  next taken =>
    rw [ite_eq_left taken]; cases h
    change 30 * 0 + (p.env.gas - _ - _ + _) ≤ _
    omega
  next free =>
  rw [ite_eq_right free,Game.asked_bind,Game.asked,List.append_nil]
  have less := (finish_next h).1
  rw [EVM.Storage.run,← construct_eval] at less
  have sums {a r pause child : Nat} (made : 30 * a + r ≤ child + 30) (room : pause + child + 30 ≤ p.env.gas) :
      30 * a + (pause + r) ≤ p.env.gas := by omega
  refine Nat.le_trans (Nat.add_le_add_left less _) (sums constructor_priced ?_)
  dsimp only
  omega

/-- One instruction pays 30 gas for each of its questions. -/
theorem next_priced (h : LocalCreate.step p = .next q) :
    30 * ((moveCreate p).asked H).length + q.env.gas ≤ p.env.gas := by
  by_cases c : Creates p
  · obtain ⟨value,off,size,rest,stack,go⟩ := create_step c h
    unfold Creates at c
    rw [moveCreate,ite_eq_left c,stack]
    exact create_priced go
  · have known := h
    rw [step_plain c] at h
    unfold Creates at c
    rw [moveCreate,ite_eq_right c,move_asked]
    cases asks : question p with
    | none => have := next_lt h; change 30 * 0 + _ ≤ _; omega
    | some b =>
      rcases question_pays asks with stop | ⟨r,go,paid⟩
      · rw [stop] at h; contradiction
      · rw [go] at h; cases h
        change 30 * 1 + _ ≤ _; omega

/-- Only the last question of a frame may stay unpaid. -/
theorem halt_priced {e : Exit} {left : Nat} (h : LocalCreate.step p = .halt e left) :
    30 * ((moveCreate p).asked H).length + left ≤ p.env.gas + 30 ∧ left ≤ p.env.gas := by
  by_cases c : Creates p
  · have quiet : left = 0 ∧ (moveCreate p).asked H = [] := by
      have answer := moveCreate_eval H p
      rw [h] at answer
      unfold Creates at c
      rw [moveCreate,ite_eq_left c] at answer ⊢
      split at answer
      next value off size rest _ =>
        unfold createStep at answer ⊢
        dsimp only at answer ⊢
        split at answer
        next stop => rw [ite_eq_left stop]; cases answer; exact ⟨rfl,rfl⟩
        split at answer
        · cases answer
        split at answer
        · cases answer
        rw [Game.eval_bind,Game.eval] at answer
        unfold LocalCreate.finish at answer
        split at answer
        · split at answer <;> cases answer
        all_goals cases answer
      · cases answer; exact ⟨rfl,rfl⟩
    rw [quiet.1,quiet.2]
    exact ⟨Nat.zero_le _,Nat.zero_le _⟩
  · rw [step_plain c] at h
    unfold Creates at c
    rw [moveCreate,ite_eq_right c,move_asked]
    have less : left ≤ p.env.gas := by
      have := drive_metered (j := p.journal) (fuel := 1) (p := p) (a := close p.journal p e left) (by rw [drive,h])
      exact this
    refine ⟨?_,less⟩
    cases asks : question p with
    | none => change 30 * 0 + _ ≤ _; omega
    | some b =>
      rcases question_pays asks with stop | ⟨r,go,_⟩
      · rw [stop] at h; cases h; change 30 * 1 + 0 ≤ _; omega
      · rw [go] at h; cases h

theorem enter_priced {t : Call} (h : LocalCreate.step p = .enter t) : (moveCreate p).asked H = [] := by
  have go := top_enter h
  have c : ¬ Creates p := fun c => by rw [step_create c] at go; contradiction
  unfold Creates at c
  rw [moveCreate,ite_eq_right c,move_asked]
  cases asks : question p with
  | none => rfl
  | some b =>
    rcases question_pays asks with stop | ⟨r,act,_⟩
    · rw [stop] at go; cases go
    · rw [act] at go; cases go

theorem any_priced : 30 * ((moveCreate p).asked H).length ≤ p.env.gas + 30 := by
  have := followCreate_count (H := H) 1 p.journal p
  rw [followCreate,Game.asked_bind,List.length_append] at this
  omega

end

namespace Adversary
variable [H : Hash] {cs : List Child} {A : Adversary cs}

def burned (l : List Deed) : Nat := (l.map Deed.gas).sum

omit H in
theorem burned_append (a b : List Deed) : burned (a ++ b) = burned a + burned b := by
  unfold burned; rw [List.map_append,List.sum_append]

/-- The game of other code is a sequence of steps, and its questions are counted. -/
structure Moved (g : Game A.Turn) (static : Bool) (w : Chain) : Prop where
  steps : ∀ asked, (∀ b ∈ g.asked H, b ∈ asked) →
    Steps cs asked static w (g.eval H).log ⟨(g.eval H).state,(g.eval H).ours⟩
  count : 30 * (g.asked H).length ≤ 30 * (g.eval H).queries + burned (g.eval H).log

structure Ran (g : Game A.Run) (entry : State) (r : Ours) (p : Process) : Prop where
  own : ∀ asked, (∀ b ∈ g.asked H, b ∈ asked) →
    Own cs asked entry r p (g.eval H).log (g.eval H).talks (g.eval H).exact (g.eval H).result (g.eval H).ours
  gas : (g.eval H).result.gasLeft ≤ p.env.gas
  count : 30 * (g.asked H).length + (g.eval H).result.gasLeft + ((g.eval H).talks.map handed).sum ≤
    30 * (g.eval H).queries + burned (g.eval H).log + p.env.gas + 30

omit H in
theorem note_free {p q : Process} (vs : List Talk) : ((note p q ++ vs).map handed).sum = (vs.map handed).sum := by
  unfold note
  split
  · exact Nat.zero_add _
  split
  · exact Nat.zero_add _
  · exact Nat.zero_add _
  · rfl

omit H in
theorem run_after (y : A.Run) (vs : List Talk) (log : List Deed) (q : Nat) : (y.after vs log q).result = y.result ∧
    (y.after vs log q).queries = q + y.queries ∧ (y.after vs log q).log = log ++ y.log ∧
    (y.after vs log q).talks = vs ++ y.talks := ⟨rfl,rfl,rfl,rfl⟩

theorem Ran.of {g : Game A.Run} {y : A.Run} {asks : List Bytes} {entry : State} {r : Ours} {p : Process}
    (value : g.eval H = y) (same : g.asked H = asks)
    (own : ∀ asked, (∀ b ∈ asks, b ∈ asked) → Own cs asked entry r p y.log y.talks y.exact y.result y.ours)
    (gas : y.result.gasLeft ≤ p.env.gas)
    (count : 30 * asks.length + y.result.gasLeft + (y.talks.map handed).sum ≤
      30 * y.queries + burned y.log + p.env.gas + 30) : Ran g entry r p :=
  ⟨by rw [value,same]; exact own,by rw [value]; exact gas,by rw [value,same]; exact count⟩

theorem own_ran {others : A.Memory → Bool → Chain → Game A.Turn}
    (moved : ∀ m static w, Moved (others m static w) static w) :
    ∀ (n : Nat) (m : A.Memory) (entry : State) (r : Ours) (p : Process), p.env.gas < n →
      Ran (A.own others n m entry r p) entry r p
  | 0, _, _, _, _, low => absurd low (Nat.not_lt_zero _)
  | n+1, m, entry, r, p, low => by
    have ih := own_ran moved n
    have any := any_priced (p := p)
    rw [Adversary.own]
    cases act : LocalCreate.step p with
    | unsupported =>
      refine .of (y := A.lost m entry r) (asks := (moveCreate p).asked H) (by rw [Game.eval_bind,moveCreate_eval,act]; rfl)
        (by rw [Game.asked_bind,moveCreate_eval,act]; exact List.append_nil _) (fun _ _ => .lost (.inl act) _) (Nat.zero_le _) ?_
      change 30 * _ + 0 + 0 ≤ 30 * 0 + 0 + _ + _
      omega
    | halt e left =>
      have ⟨cost,less⟩ := halt_priced act
      refine .of (y := {memory := m, ours := r, result := close entry p e left}) (asks := (moveCreate p).asked H)
        (by rw [Game.eval_bind,moveCreate_eval,act]; rfl)
        (by rw [Game.asked_bind,moveCreate_eval,act]; exact List.append_nil _) (fun _ _ => .halt act) less ?_
      change 30 * _ + left + 0 ≤ 30 * 0 + 0 + _ + _
      omega
    | next q =>
      have cost := next_priced act
      have less := top_less act
      by_cases h : ∃ x : Child × Bytes × Nat, Adopts cs p q x.1 x.2.1 x.2.2
      · have rest := ih m entry (if (raised p q).Fails then r else ((Talk.mk p (.created q)).fresh,h.choose.1) :: r) q (by omega)
        refine .of (y := ((A.own others n m entry _ q).eval H).after (note p q) [.child h.choose.1 h.choose.2.1 h.choose.2.2 ⟨p,.created q⟩])
          (asks := (moveCreate p).asked H ++ (A.own others n m entry _ q).asked H)
          (by rw [Game.eval_bind,moveCreate_eval,act]; dsimp only; rw [dite_eq_left h,Game.eval_bind]; rfl)
          (by rw [Game.asked_bind,moveCreate_eval,act]; dsimp only; rw [dite_eq_left h,Game.asked_bind]
              exact congrArg _ (List.append_nil _))
          (fun asked sub => .adopt h.choose_spec act (fun b m => sub b (List.mem_append_left _ m))
            (rest.own asked fun b m => sub b (List.mem_append_right _ m)))
          (Nat.le_trans rest.gas (Nat.le_of_lt less)) ?_
        have count := rest.count
        have free : burned [.child h.choose.1 h.choose.2.1 h.choose.2.2 ⟨p,.created q⟩] = 0 := rfl
        simp only [run_after,note_free,burned_append,free,List.length_append]
        omega
      · have rest := ih m entry r q (by omega)
        refine .of (y := ((A.own others n m entry r q).eval H).after (note p q) [])
          (asks := (moveCreate p).asked H ++ (A.own others n m entry r q).asked H)
          (by rw [Game.eval_bind,moveCreate_eval,act]; dsimp only; rw [dite_eq_right h,Game.eval_bind]; rfl)
          (by rw [Game.asked_bind,moveCreate_eval,act]; dsimp only; rw [dite_eq_right h,Game.asked_bind]
              exact congrArg _ (List.append_nil _))
          (fun asked sub => .next act (fun b m => sub b (List.mem_append_left _ m))
            (rest.own asked fun b m => sub b (List.mem_append_right _ m)))
          (Nat.le_trans rest.gas (Nat.le_of_lt less)) ?_
        have count := rest.count
        simp only [run_after,note_free,List.length_append,List.nil_append]
        omega
    | enter t =>
      have go := top_enter act
      have quiet := enter_priced act
      by_cases h : ∃ C, (t.child.owner,C) ∈ r
      · by_cases other : t.child.codeAt ≠ t.child.owner
        · refine .of (y := A.lost m entry r) (asks := [])
            (by rw [Game.eval_bind,moveCreate_eval,act]; dsimp only; rw [dite_eq_left h,ite_eq_left other]; rfl)
            (by rw [Game.asked_bind,moveCreate_eval,act,quiet]; dsimp only; rw [dite_eq_left h,ite_eq_left other]; rfl)
            (fun _ _ => .lost (.inr ⟨t,h.choose,act,h.choose_spec,other⟩) _) (Nat.zero_le _) ?_
          change 0 ≤ _
          omega
        have small := (enter_gas go (b := ⟨t.entry,.exception,0,[]⟩) (Nat.zero_le _)).1
        have child := ih m t.entry r (start t.entry t.child) (show t.child.gas < n by omega)
        let b := (A.own others n m t.entry r (start t.entry t.child)).eval H
        have paid := enter_gas go (b := b.result) child.gas
        have rest := ih b.memory entry (settle ⟨t.entry,r⟩ b.ours b.result).ours (resume t b.result) (by omega)
        refine .of (y := ((A.own others n b.memory entry (settle ⟨t.entry,r⟩ b.ours b.result).ours (resume t b.result)).eval H).after
            [⟨p,.called t b.result⟩] (b.log ++ [.visit ⟨h.choose,t.entry,r,t.child,b.talks,b.exact,b.result⟩]) b.queries)
          (asks := (A.own others n m t.entry r (start t.entry t.child)).asked H ++
            (A.own others n b.memory entry (settle ⟨t.entry,r⟩ b.ours b.result).ours (resume t b.result)).asked H)
          (by rw [Game.eval_bind,moveCreate_eval,act]; dsimp only
              rw [dite_eq_left h,ite_eq_right other,Game.eval_bind,Game.eval_bind]; rfl)
          (by rw [Game.asked_bind,moveCreate_eval,act,quiet]; dsimp only
              rw [dite_eq_left h,ite_eq_right other,Game.asked_bind,Game.asked_bind,List.nil_append]
              exact congrArg (_ ++ ·) (List.append_nil _))
          (fun asked sub => .call act (.ours h.choose_spec (Decidable.not_not.mp other)
              (child.own asked fun b m => sub b (List.mem_append_left _ m)))
            (rest.own asked fun b m => sub b (List.mem_append_right _ m)))
          (Nat.le_trans rest.gas (by omega)) ?_
        have one := child.count
        have two := rest.count
        have visit : burned [.visit ⟨h.choose,t.entry,r,t.child,b.talks,b.exact,b.result⟩] =
          100 + (t.child.gas - b.result.gasLeft - (b.talks.map handed).sum) := rfl
        have talk : handed ⟨p,.called t b.result⟩ = t.child.gas - b.result.gasLeft := rfl
        simp only [run_after,burned_append,visit,talk,List.length_append,List.cons_append,List.nil_append,List.map_cons,
          List.sum_cons]
        change _ + b.result.gasLeft + (b.talks.map handed).sum ≤ 30 * b.queries + burned b.log + t.child.gas + 30 at one
        omega
      · have answer := moved (A.hears m (.called t.child)) t.child.readOnly ⟨t.entry,r⟩
        let b := (others (A.hears m (.called t.child)) t.child.readOnly ⟨t.entry,r⟩).eval H
        let exit := if (data b.exit).length < 2^64 then b.exit else .exception
        let a : Outcome := ⟨if exit.success = true then b.state else t.entry,exit,min b.left t.child.gas,[]⟩
        have less : a.gasLeft ≤ t.child.gas := Nat.min_le_right _ _
        have paid := enter_gas go (b := a) less
        have rest := ih b.memory entry (settle ⟨t.entry,r⟩ b.ours a).ours (resume t a) (by omega)
        have short : (data a.exit).length < 2^64 := by
          change (data (if (data b.exit).length < 2^64 then b.exit else .exception)).length < _
          split
          · assumption
          · exact Nat.two_pow_pos 64
        refine .of (y := ((A.own others n b.memory entry (settle ⟨t.entry,r⟩ b.ours a).ours (resume t a)).eval H).after
            [⟨p,.called t a⟩] b.log b.queries)
          (asks := (others (A.hears m (.called t.child)) t.child.readOnly ⟨t.entry,r⟩).asked H ++
            (A.own others n b.memory entry (settle ⟨t.entry,r⟩ b.ours a).ours (resume t a)).asked H)
          (by rw [Game.eval_bind,moveCreate_eval,act]; dsimp only
              rw [dite_eq_right h,Game.eval_bind,Game.eval_bind]; rfl)
          (by rw [Game.asked_bind,moveCreate_eval,act,quiet]; dsimp only
              rw [dite_eq_right h,Game.asked_bind,Game.asked_bind,List.nil_append]
              exact congrArg (_ ++ ·) (List.append_nil _))
          (fun asked sub => .call act (.others (w := ⟨b.state,b.ours⟩) (fun C m => h ⟨C,m⟩)
              (answer.steps asked fun b m => sub b (List.mem_append_left _ m)) rfl less short)
            (rest.own asked fun b m => sub b (List.mem_append_right _ m)))
          (Nat.le_trans rest.gas (by omega)) ?_
        have one := answer.count
        have two := rest.count
        have talk : handed ⟨p,.called t a⟩ = t.child.gas - a.gasLeft := rfl
        simp only [run_after,burned_append,talk,List.length_append,List.cons_append,List.nil_append,List.map_cons,
          List.sum_cons]
        change _ ≤ 30 * b.queries + burned b.log at one
        omega

theorem Moved.of {g : Game A.Turn} {y : A.Turn} {asks : List Bytes} {static : Bool} {w : Chain}
    (value : g.eval H = y) (same : g.asked H = asks)
    (steps : ∀ asked, (∀ b ∈ asks, b ∈ asked) → Steps cs asked static w y.log ⟨y.state,y.ours⟩)
    (count : 30 * asks.length ≤ 30 * y.queries + burned y.log) : Moved g static w :=
  ⟨by rw [value,same]; exact steps,by rw [value,same]; exact count⟩

omit H in
theorem turn_after (y : A.Turn) (log : List Deed) (q : Nat) : (y.after log q).state = y.state ∧
    (y.after log q).ours = y.ours ∧ (y.after log q).queries = q + y.queries ∧ (y.after log q).log = log ++ y.log :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem others_moved : ∀ (n : Nat) (m : A.Memory) (static : Bool) (w : Chain),
    Moved (A.others n m static w) static w
  | 0, m, static, w => by
    rw [Adversary.others]
    exact ⟨fun _ _ => .done w,Nat.zero_le _⟩
  | n+1, m, static, w => by
    have ih := others_moved n
    have ⟨value,same⟩ := Game.counted_run H (A.next m static w)
    rw [Adversary.others]
    cases eq : (A.next m static w).eval H with
    | mk m' move =>
    rw [eq] at value
    generalize asks : (A.next m static w).asked H = own at value same
    cases move with
    | leave exit left =>
      refine .of (y := {memory := m', ours := w.ours, state := w.state, exit, left, queries := own.length}) (asks := own)
        (by rw [Game.eval_bind,value]; rfl) (by rw [Game.asked_bind,value,same]; exact List.append_nil _)
        (fun _ _ => .done w) (Nat.le_refl _)
    | drift k ok =>
      have rest := ih m' static ⟨k,w.ours⟩
      refine .of (y := ((A.others n m' static ⟨k,w.ours⟩).eval H).after [] own.length)
        (asks := own ++ (A.others n m' static ⟨k,w.ours⟩).asked H)
        (by rw [Game.eval_bind,value]; dsimp only; rw [Game.eval_bind]; rfl)
        (by rw [Game.asked_bind,value,same]; dsimp only; rw [Game.asked_bind]; exact congrArg (_ ++ ·) (List.append_nil _))
        (fun asked sub => .drift ok (rest.steps asked fun b m => sub b (List.mem_append_right _ m))) ?_
      have := rest.count
      simp only [turn_after,List.length_append,List.nil_append]
      omega
    | enter C f k ok =>
      have call := own_ran ih (f.gas+1) m' k w.ours (start k f) (Nat.lt_succ_self _)
      let b := (A.own (A.others n) (f.gas+1) m' k w.ours (start k f)).eval H
      let d := Deed.visit ⟨C,k,w.ours,f,b.talks,b.exact,b.result⟩
      have rest := ih (A.hears b.memory (.done d)) static (settle w b.ours b.result)
      refine .of (y := ((A.others n (A.hears b.memory (.done d)) static (settle w b.ours b.result)).eval H).after
          (b.log ++ [d]) (own.length + b.queries))
        (asks := own ++ ((A.own (A.others n) (f.gas+1) m' k w.ours (start k f)).asked H ++
          (A.others n (A.hears b.memory (.done d)) static (settle w b.ours b.result)).asked H))
        (by rw [Game.eval_bind,value]; dsimp only; rw [Game.eval_bind,Game.eval_bind]; rfl)
        (by rw [Game.asked_bind,value,same]; dsimp only; rw [Game.asked_bind,Game.asked_bind]
            exact congrArg (fun x => own ++ (_ ++ x)) (List.append_nil _))
        (fun asked sub => .enter ok (.ours ok.ours ok.code (call.own asked fun b m =>
            sub b (List.mem_append_right _ (List.mem_append_left _ m))))
          (rest.steps asked fun b m => sub b (List.mem_append_right _ (List.mem_append_right _ m)))) ?_
      have one := call.count
      have two := rest.count
      have visit : burned [d] = 100 + (f.gas - b.result.gasLeft - (b.talks.map handed).sum) := rfl
      simp only [turn_after,burned_append,visit,List.length_append]
      change _ + b.result.gasLeft + (b.talks.map handed).sum ≤ 30 * b.queries + burned b.log + f.gas + 30 at one
      omega
    | create C o ok =>
      have cost := birthGame_count (H := H) o (C.package.initcode C.init o)
      let b := birth o (C.package.initcode C.init o)
      have rest := ih (A.hears m' (.done (.birth C o b))) static (founded o C w.ours b)
      refine .of (y := ((A.others n (A.hears m' (.done (.birth C o b))) static (founded o C w.ours b)).eval H).after
          [.birth C o b] own.length)
        (asks := own ++ ((birthGame o (C.package.initcode C.init o)).asked H ++
          (A.others n (A.hears m' (.done (.birth C o b))) static (founded o C w.ours b)).asked H))
        (by rw [Game.eval_bind,value]; dsimp only; rw [Game.eval_bind,birthGame_eval,Game.eval_bind]; rfl)
        (by rw [Game.asked_bind,value,same]; dsimp only; rw [Game.asked_bind,birthGame_eval,Game.asked_bind]
            exact congrArg (fun x => own ++ (_ ++ x)) (List.append_nil _))
        (fun asked sub => .create ok (fun b m => sub b (List.mem_append_right _ (List.mem_append_left _ m)))
          (rest.steps asked fun b m => sub b (List.mem_append_right _ (List.mem_append_right _ m)))) ?_
      have two := rest.count
      have made : burned [.birth C o b] = o.gas := rfl
      simp only [turn_after,burned_append,made,List.length_append]
      omega
    | attempt =>
      have lost := ih m' static w
      let b := (A.others n m' static w).eval H
      have rest := ih (A.hears b.memory .undone) static w
      refine .of (y := ((A.others n (A.hears b.memory .undone) static w).eval H).after b.log (own.length + b.queries))
        (asks := own ++ ((A.others n m' static w).asked H ++ (A.others n (A.hears b.memory .undone) static w).asked H))
        (by rw [Game.eval_bind,value]; dsimp only; rw [Game.eval_bind,Game.eval_bind]; rfl)
        (by rw [Game.asked_bind,value,same]; dsimp only; rw [Game.asked_bind,Game.asked_bind]
            exact congrArg (fun x => own ++ (_ ++ x)) (List.append_nil _))
        (fun asked sub => .undone (lost.steps asked fun b m => sub b (List.mem_append_right _ (List.mem_append_left _ m)))
          (rest.steps asked fun b m => sub b (List.mem_append_right _ (List.mem_append_right _ m)))) ?_
      have one := lost.count
      have two := rest.count
      simp only [turn_after,burned_append,List.length_append]
      change _ ≤ 30 * b.queries + burned b.log at one
      omega

/-- Several transactions are a history. -/
structure Past (g : Game A.Turn) (w : Chain) : Prop where
  history : ∀ asked, (∀ b ∈ g.asked H, b ∈ asked) →
    History cs asked w (g.eval H).log ⟨(g.eval H).state,(g.eval H).ours⟩
  count : 30 * (g.asked H).length ≤ 30 * (g.eval H).queries + burned (g.eval H).log

theorem Past.of {g : Game A.Turn} {y : A.Turn} {asks : List Bytes} {w : Chain} (value : g.eval H = y)
    (same : g.asked H = asks) (history : ∀ asked, (∀ b ∈ asks, b ∈ asked) → History cs asked w y.log ⟨y.state,y.ours⟩)
    (count : 30 * asks.length ≤ 30 * y.queries + burned y.log) : Past g w :=
  ⟨by rw [value,same]; exact history,by rw [value,same]; exact count⟩

theorem play_past (moves : Nat) : ∀ (n : Nat) (m : A.Memory) (w : Chain), Past (A.play moves n m w) w
  | 0, m, w => by
    rw [Adversary.play]
    exact ⟨fun _ _ => .done w,Nat.zero_le _⟩
  | n+1, m, w => by
    have ih := play_past moves n
    have ⟨value,same⟩ := Game.counted_run H (A.opens m w)
    rw [Adversary.play]
    cases eq : (A.opens m w).eval H with
    | mk m' k =>
    rw [eq] at value
    generalize (A.opens m w).asked H = own at value same
    cases k with
    | none =>
      exact .of (y := {memory := m', ours := w.ours, state := w.state, queries := own.length}) (asks := own)
        (by rw [Game.eval_bind,value]; rfl) (by rw [Game.asked_bind,value,same]; exact List.append_nil _)
        (fun _ _ => .done w) (Nat.le_refl _)
    | some k =>
      have first := others_moved moves m' false ⟨k,w.ours⟩
      let b := (A.others moves m' false ⟨k,w.ours⟩).eval H
      have rest := ih b.memory ⟨b.state,b.ours⟩
      refine .of (y := ((A.play moves n b.memory ⟨b.state,b.ours⟩).eval H).after b.log (own.length + b.queries))
        (asks := own ++ ((A.others moves m' false ⟨k,w.ours⟩).asked H ++ (A.play moves n b.memory ⟨b.state,b.ours⟩).asked H))
        (by rw [Game.eval_bind,value]; dsimp only; rw [Game.eval_bind,Game.eval_bind]; rfl)
        (by rw [Game.asked_bind,value,same]; dsimp only; rw [Game.asked_bind,Game.asked_bind]
            exact congrArg (fun x => own ++ (_ ++ x)) (List.append_nil _))
        (fun asked sub => .next k.2
          (first.steps asked fun b m => sub b (List.mem_append_right _ (List.mem_append_left _ m)))
          (rest.history asked fun b m => sub b (List.mem_append_right _ (List.mem_append_right _ m)))) ?_
      have one := first.count
      have two := rest.count
      simp only [turn_after,burned_append,List.length_append]
      change _ ≤ 30 * b.queries + burned b.log at one
      omega

/-- The whole game is a history of the world that `start` returns, and knows what was hashed for that world. -/
theorem game_past (moves turns : Nat) (start : Game Chain) :
    Past (A.game moves turns start) (start.eval H) ∧ ∀ b ∈ start.asked H, b ∈ (A.game moves turns start).asked H := by
  have ⟨value,same⟩ := Game.counted_run H start
  have rest := play_past (H := H) moves turns A.first (start.eval H)
  have asks : (A.game moves turns start).asked H = start.asked H ++ (A.play moves turns A.first (start.eval H)).asked H := by
    rw [Adversary.game,Game.asked_bind,value,same]; dsimp only
    rw [Game.asked_bind]; exact congrArg (_ ++ ·) (List.append_nil _)
  refine ⟨.of (y := ((A.play moves turns A.first (start.eval H)).eval H).after [] (start.asked H).length)
    (by rw [Adversary.game,Game.eval_bind,value]; dsimp only; rw [Game.eval_bind]; rfl) asks
    (fun asked sub => rest.history asked fun b m => sub b (List.mem_append_right _ m)) ?_,
    fun b m => by rw [asks]; exact List.mem_append_left _ m⟩
  have count := rest.count
  simp only [turn_after,List.length_append,List.nil_append]
  omega

end Adversary

theorem Path.more [H : Hash] {asked asked' : List Bytes} {p q : Process} {vs : List Talk} (path : Path asked p vs q)
    (sub : ∀ b ∈ asked, b ∈ asked') : Path asked' p vs q := by
  induction path with
  | here p => exact .here p
  | next act asks _ ih => exact .next act (fun b m => sub b (asks b m)) ih
  | call act _ ih => exact .call act ih

/-- Every frame comes to an end if every call that it makes does, because each instruction costs gas. So a run of
    our code that goes on for ever is not missing in the histories: there is none. In the game of `likely`, `own_ran`
    says the same: one step more than the gas is enough. `Frames.known` excludes an end outside of the machine. -/
theorem Path.ends [H : Hash] (answer : Call → Outcome) (less : ∀ t, (answer t).gasLeft ≤ t.child.gas) :
    ∀ (n : Nat) (p : Process), p.env.gas < n → ∃ asked vs q, Path asked p vs q ∧
      ((∃ e left, LocalCreate.step q = .halt e left) ∨ LocalCreate.step q = .unsupported)
  | 0, _, low => absurd low (Nat.not_lt_zero _)
  | n+1, p, low => by
    cases act : LocalCreate.step p with
    | unsupported => exact ⟨[],[],p,.here p,.inr act⟩
    | halt e left => exact ⟨[],[],p,.here p,.inl ⟨e,left,act⟩⟩
    | next q =>
      have smaller := top_less act
      obtain ⟨asked,vs,r,path,stop⟩ := Path.ends answer less n q (by omega)
      exact ⟨(moveCreate p).asked H ++ asked,note p q ++ vs,r,.next act (fun _ m => List.mem_append_left _ m)
        (path.more fun _ m => List.mem_append_right _ m),stop⟩
    | enter t =>
      have paid := (enter_gas (top_enter act) (b := answer t) (less t)).2
      obtain ⟨asked,vs,r,path,stop⟩ := Path.ends answer less n (resume t (answer t)) (by omega)
      exact ⟨asked,⟨p,.called t (answer t)⟩ :: vs,r,.call act path,stop⟩

/-- What a certificate means, for one family. -/
theorem Certificate.guarantee {cs : List Child} (cert : Certificate cs) : Guarantee cs where
  affordable := cert.affordable
  endowed := cert.endowed
  wire := cert.wire
  usual C m := (cert.creation C m).usual
  children := cert.children
  determined := cert.determined
  confined := cert.confined
  peers := cert.peers
  exact _ _ _ _ _ _ standing sub past safe := cert.exact standing sub past safe
  likely A moves turns queries gas F start stands few cheap domain nodup cover away H agree := by
    refine Pr_le (by decide) (Nat.le_trans (Nat.mul_le_mul_right _ (count_mono (Y := fun K =>
      Collides K (risk cs) ((A.game moves turns start).asked K)) ?_)) (collision_count (risk cs) (queries + gas/30)
        (A.game moves turns start) nodup away cover (fun K => ?_) H agree cert.clean))
    · intro K _ bad
      refine Classical.byContradiction fun safe => bad ?_
      have ⟨past,sub⟩ := Adversary.game_past (H := K) (A := A) moves turns start
      exact cert.exact (H := K) (stands K fun h => safe (h.mono sub)) sub (past.history _ fun _ m => m) safe
    · have count := (Adversary.game_past (H := K) (A := A) moves turns start).1.count
      have q := few K
      have g := cheap K
      unfold Adversary.burned at count
      omega

theorem whole : Theorem := fun _ cert => cert.guarantee

end Hence.Core.Open
