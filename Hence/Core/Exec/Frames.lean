import Hence.Core.Exec.Path
import Hence.Core.Exec.Bounded

/-! From verified leaves to the certificate of a contract that calls others. -/
namespace Hence.Core

/-! ### Valid states -/

namespace Spec
variable {p : Core.Spec} {c : Ctx} {V : State → Prop}

/-- Every end of the flow is in `V`, if every call that leaves a window open
returns in `V`. -/
def Flow.Ends (V : State → Prop) : Flow → Prop
  | .done r => V r.state
  | .fail _ => True
  | .stuck => True
  | .call _ w k => ∀ s a, (w = none ∨ V s) → Flow.Ends V (k s a)

private def Sure (p : Core.Spec) (first : Bool) (f : Frame) : Prop := first = true ∨ Valid p f.state

private theorem finish_ends {first : Bool} {outs : List Slot} {vs : List Nat} {f : Frame}
    (v : Sure p first f) : (finish p first outs vs f).Ends (Valid p) := by
  cases e : finish p first outs vs f with
  | done r => exact finish_valid v e
  | fail | stuck => trivial
  | call =>
    unfold finish at e
    split at e
    · contradiction
    split at e <;> contradiction

private theorem step_ends {first : Bool} {f : Frame} {next : Frame → Flow} (st : Step)
    (ok : ∀ g, Sure p first g → (next g).Ends (Valid p)) (v : Sure p first f) :
    (st.run p first c f next).Ends (Valid p) := by
  cases st <;> unfold Step.run <;> dsimp only
  all_goals
    repeat' first
      | trivial
      | exact ok _ v
      | exact ok _ (.inr (Or.resolve_left (by assumption) (by nofun)))
      | (intro s a w; dsimp only)
      | split

private theorem body_ends {first : Bool} (body : Body) : ∀ {f : Frame} {back : List Nat → Frame → Flow}
    {next : Frame → Flow}, (∀ vs g, Sure p first g → (back vs g).Ends (Valid p)) →
    (∀ g, Sure p first g → (next g).Ends (Valid p)) → Sure p first f →
    (body.run p first c f back next).Ends (Valid p) := by
  induction body with
  | stop => intro f back next _ hn v; exact hn _ v
  | ret es =>
    intro f back next hb _ v
    rw [Body.run]
    split
    · exact hb _ _ v
    · trivial
  | step _ _ st rest ih =>
    intro f back next hb hn v
    rw [Body.run]
    exact step_ends st (fun g w => ih hb hn w) v
  | branch _ test yes no rest iy ino ir =>
    intro f back next hb hn v
    rw [Body.run]
    split
    · trivial
    · exact ino hb (fun g w => ir hb hn (f := {g with env := f.env}) w) v
    · exact iy hb (fun g w => ir hb hn (f := {g with env := f.env}) w) v
  | inline _ _ _ args body rest ib ir =>
    intro f back next hb hn v
    rw [Body.run]
    split
    · trivial
    · next vs _ =>
      exact ib (fun vs g w => ir hb hn (f := {g with env := f.env ++ vs}) w)
        (fun g w => ir hb hn (f := {g with env := f.env ++ []}) w) (f := {f with env := vs}) v

private theorem flow_ends {first : Bool} {m : Method} {s : State} {args : List Nat} (v : first = true ∨ Valid p s) :
    (m.flow p first s c args).Ends (Valid p) := by
  unfold Method.flow
  split
  · trivial
  split
  · trivial
  exact body_ends m.body (fun _ _ w => finish_ends w) (fun _ w => finish_ends w) v

end Spec

theorem Spec.enter_ends {p : Core.Spec} {s : Spec.State} {c : Spec.Ctx} {i : Spec.Input}
    (v : Spec.Valid p s) : (p.enter s c i).Ends (Spec.Valid p) := by
  unfold Spec.enter
  split
  · trivial
  · split
    · exact Spec.flow_ends (.inr v)
    · trivial
  · split
    · exact Spec.flow_ends (.inr v)
    · trivial

/-! ### From conditions to the certificate -/

namespace Exec
open EVM World World.Execution
open World.Calls hiding data

variable [H : Hash] {P : Package} {asked : List EVM.Bytes} {me : Address} {φ : Phase} {σ : Val} {l : Leaf}
  {xs : List Sent} {vs : List Talk} {g : Spec.Flow}

omit H in
theorem Follows.ends {V : Spec.State → Prop} {f : Spec.Flow} {xs : List Heard} (h : Follows f xs g) (e : f.Ends V)
    (known : ∀ x ∈ xs, x.during ≠ [] → V x.state) : g.Ends V := by
  induction h with
  | nil => exact e
  | call _ _ _ ih => exact ih (e _ _ (.inl rfl)) fun x m => known x (List.mem_cons_of_mem _ m)
  | window some_ _ _ _ ih =>
    exact ih (e _ _ (.inr (known _ List.mem_cons_self some_))) fun x m => known x (List.mem_cons_of_mem _ m)

theorem Told.reply {flow : Spec.Flow} {pre : List Sent} {x : Sent} {v : Talk} (h : Told P asked me φ flow σ pre x v)
    (q : Spec.Request) (meets : (x.heard σ).Meets q) : v.reply q = (x.heard σ).reply q := by
  obtain ⟨parent,result⟩ := v
  have answer := h.answer
  cases made : x.made with
  | some name =>
    rw [made] at answer
    obtain ⟨p,rest,e,top,said⟩ := answer
    cases e
    cases q with
    | call =>
      have none_ : x.made = none := meets.1
      rw [made] at none_; cases none_
    | send =>
      have none_ : x.made = none := meets.made_send
      rw [made] at none_; cases none_
    | create =>
      change (match p.cpu.stack with | [] | 0 :: _ => Spec.Reply.failed p.returnData | a :: _ => .returned [a]) =
        if σ.var x.id = 0 then .failed (σ.reply x.id) else .returned [σ.var x.id]
      rw [top,said]
      generalize σ.var x.id = w
      cases w with
      | zero => rfl
      | succ w => exact (ite_eq_right (Nat.succ_ne_zero w)).symm
  | none =>
  rw [made] at answer
  have plain : ∀ name inputs args value, q ≠ .create name inputs args value := by
    rintro name inputs args value rfl
    have : x.made = some name := meets.1
    rw [made] at this; cases this
  rcases answer with ⟨e,no,quiet⟩ | ⟨t,b,e,ok,data,code⟩
  · cases e
    cases q with
    | call | send => exact ((ite_eq_left no).trans (congrArg Spec.Reply.failed quiet)).symm
    | create => exact absurd rfl (plain _ _ _ _)
  · have said : (Talk.mk parent result).reply q = Abi.reply (b.pending.ledger.code t.child.codeAt) q b.exit := by
      rcases e with e | e <;> cases e <;> rfl
    rw [said]
    have failed (bad : b.exit.success = false) : (x.heard σ).reply q = .failed (World.Calls.data b.exit) := by
      rw [bad] at ok
      cases q with
      | call | send => exact (ite_eq_left ok).trans (congrArg Spec.Reply.failed data)
      | create => exact absurd rfl (plain _ _ _ _)
    obtain ⟨pending,exit,left,seen⟩ := b
    cases exit with
    | returned bs =>
      have ok : σ.var x.id = 1 := ok
      have code : σ.var (x.id+1) = (pending.ledger.code t.child.codeAt).length := code
      have data : σ.reply x.id = bs := data
      cases q with
      | call to v sig args trust =>
        unfold Abi.reply Heard.reply Sent.heard
        simp only [ok,code,data,List.length_eq_zero_iff,Nat.one_ne_zero,↓reduceIte]
      | send => unfold Abi.reply Heard.reply Sent.heard; simp only [ok,Nat.one_ne_zero,↓reduceIte]
      | create => exact absurd rfl (plain _ _ _ _)
    | reverted | exception | refused => rw [failed rfl]; cases q <;> rfl

theorem Tells.take {flow : Spec.Flow} {pre : List Sent} {n : Nat} (h : Tells P asked me φ flow σ pre xs vs) :
    ∃ m, Tells P asked me φ flow σ pre (xs.take n) (vs.take m) := by
  induction h generalizing n with
  | nil => exact ⟨0,by rw [List.take_nil]; exact .nil⟩
  | skip idle _ ih => obtain ⟨m,h⟩ := ih (n := n); exact ⟨m+1,.skip idle h⟩
  | cons head _ ih => cases n with
    | zero => exact ⟨0,.nil⟩
    | succ n => obtain ⟨m,h⟩ := ih (n := n); exact ⟨m+1,.cons head h⟩

/-- What the code asked for is what the talk was about. -/
theorem Told.sends {flow : Spec.Flow} {pre : List Sent} {x : Sent} {v : Talk} (h : Told P asked me φ flow σ pre x v)
    (q : Spec.Request) (sends : (x.heard σ).Meets q) : P.Sends v q := by
  have asks := h.asks
  cases q with
  | call =>
    rw [show x.made = none from sends.1] at asks
    exact asks.trans sends.2.2.symm
  | send target value gas =>
    have made : x.made = none := sends.made_send
    rw [made] at asks
    have names := h.full made
    cases gas with
    | none =>
      have all : x.gas = none := sends.2.1
      rw [all] at names
      exact ⟨asks.trans sends.2.2.symm,names⟩
    | some g =>
      obtain ⟨_,same,c,named,le⟩ := sends
      have named : x.gas = some c := named
      rw [named] at names
      obtain ⟨r,is,most⟩ := names
      exact ⟨asks.trans (congrArg some same),r,is,Nat.le_trans most le⟩
  | create name inputs args value =>
    rw [show x.made = some name from sends.1] at asks
    obtain ⟨init,known,makes⟩ := asks
    have same : ((if x.static then World.Kind.staticCall else .call (x.value.den σ)),x.target.den σ % 2^160,x.data.den σ) =
      (.call value,0,Abi.encode inputs args) := sends.2
    simp only [Prod.mk.injEq] at same
    obtain ⟨kind,_,data⟩ := same
    have value_ : x.value.den σ = value := by split at kind <;> cases kind; rfl
    exact ⟨init,known,by rw [makes,value_,data]⟩

/-- What is true of the calls that were made is true of the answers on the path. -/
theorem Tells.sincere {says : Says} {flow f : Spec.Flow} {pre : List Sent} (h : Tells P asked me φ flow σ pre xs vs)
    (before : Follows flow (pre.map (·.heard σ)) f) (honest : P.Honest asked me says f vs) :
    Sincere says f (xs.map (·.heard σ)) := by
  induction h generalizing f with
  | nil => exact .nil f
  | skip idle _ ih =>
    cases honest with
    | over ends =>
      refine ih before ?_
      cases rest : ‹List Talk› with
      | nil => exact .nil f
      | cons => exact .over ends
    | call _ _ over => exact ih before (over idle)
  | @cons pre x v xs vs head _ ih =>
    cases honest with
    | over ends =>
      cases f with
      | call q w k => exact absurd rfl (ends q w k)
      | done | fail | stuck => trivial
    | @call q w k _ _ here rest =>
      intro under sends
      have sent := head.sends q sends
      have same := head.reply q sends
      refine ⟨same ▸ here sent,same ▸ ih ?_ (rest sent (σ.state x.id) ?_)⟩
      · rw [List.map_append,same]
        refine before.append ?_
        cases w with
        | none => exact .call under sends (.nil _)
        | some w => exact .window under.1 under.2 sends (.nil _)
      · cases w with
        | none => trivial
        | some w =>
          obtain ⟨_,q',u,k',follows,_,_,_,back⟩ := head.window under.1
          cases follows.unique before
          exact back

/-- The specification goes the same way as the frame. -/
theorem Tells.walk {flow f : Spec.Flow} {pre : List Sent} (h : Tells P asked me φ flow σ pre xs vs)
    (before : Follows flow (pre.map (·.heard σ)) f) (to : Follows f (xs.map (·.heard σ)) g) :
    P.Walk asked me (Sound.blockTime σ.base) φ f vs g := by
  induction h generalizing f with
  | nil => cases to; exact .nil _
  | skip idle _ ih => exact .skip idle (ih before to)
  | @cons pre x v xs vs head _ ih =>
    cases to with
    | @call q k _ _ _ none_ sends tail =>
      refine .shut (σ.state x.id) (head.sends q sends) (head.shut none_) ?_
      rw [head.reply q sends]
      refine ih ?_ tail
      rw [List.map_append]
      exact before.append (.call none_ sends (.nil _))
    | @window q w k _ _ _ some_ same sends tail =>
      obtain ⟨names,q',u,k',follows,phase,moves,still,back⟩ := head.window some_
      cases follows.unique before
      refine .window (head.sends q sends) names phase moves still back ?_
      rw [head.reply q sends]
      refine ih ?_ tail
      rw [List.map_append]
      exact before.append (.window (x := x.heard σ) some_ rfl sends (.nil _))

omit H in
/-- During a call with a window an entry that finds its way open is an entry
like any other. All others fail and return nothing. -/
theorem doors_flow [Hash] {w : Way} {W : Spec.Window} {c : Spec.Ctx} {g : Nat}
    (target : w.Meets P.spec σ.frame.data) (guard : P.guard = some g) (taken : σ.tstore 0 g ≠ 0)
    (found : P.windows.lookup (σ.tstore 0 g) = some W.methods) :
    P.Opens (w.doors P) σ ∧ P.flow c (Abi.input P.spec σ.frame.data) (.busy (some W)) =
        P.spec.enter W.state c (Abi.input P.spec σ.frame.data) ∨
      ¬ P.Opens (w.doors P) σ ∧ P.flow c (Abi.input P.spec σ.frame.data) (.busy (some W)) = .fail .empty := by
  have opens : P.Opens (w.doors P) σ ↔ σ.tstore 0 g ∈ w.doors P :=
    ⟨fun h => h g guard,fun h k e => by rw [guard] at e; cases e; exact h⟩
  have listed : σ.tstore 0 g ∈ P.windows.map (·.1) := by
    obtain ⟨l,r,e,_⟩ := List.lookup_eq_some_iff.mp found
    rw [e]; simp
  have named : σ.tstore 0 g ∈ w.doors P ↔ (w.runs P.spec).any (W.methods.contains ·.name) = true := by
    unfold Way.doors
    cases w.runs P.spec with
    | none => simp [taken]
    | some m => simp only [List.mem_cons,taken,false_or,List.mem_filter,listed,true_and,found,Option.any_some]
  have input : P.spec.found (Abi.input P.spec σ.frame.data) = w.runs P.spec ∨ Abi.input P.spec σ.frame.data = .invalid := by
    cases e : Abi.input P.spec σ.frame.data with
    | invalid => exact .inr rfl
    | plain => exact .inl (target.2 e).symm
    | method sig args =>
      unfold Abi.input at e
      rw [target.1] at e
      cases w with
      | method m =>
        dsimp only [Way.method?] at e
        repeat' split at e
        all_goals cases e
        exact .inl rfl
      | _ =>
        dsimp only [Way.method?] at e
        repeat' split at e
        all_goals cases e
  rw [opens]
  unfold Package.flow Package.turn Spec.reenter
  dsimp only
  rcases input with same | bad
  · rw [same]
    by_cases h : (w.runs P.spec).any (W.methods.contains ·.name) = true
    · exact .inl ⟨named.mpr h,ite_eq_left h⟩
    · exact .inr ⟨fun o => h (named.mp o),ite_eq_right h⟩
  · rw [bad]
    by_cases h : σ.tstore 0 g ∈ w.doors P
    · exact .inl ⟨h,rfl⟩
    · exact .inr ⟨h,rfl⟩

end Exec

/-- The runtime as the executor sees it if it calls others. Then its size counts as well. -/
def Package.code (P : Package) (helps : List Exec.Help := []) : Exec.Code := {P.text with whole := true}.facing (P.outside helps)

/-- What a package certificate supplies for a runtime that calls others, if every method gets only
arguments that it may expect. `helps` are the places where it asks a library. -/
structure Package.CheckedFor (P : Package) (N : Exec.Needs) (helps : List Exec.Help := []) : Prop where
  /-- The heads of loops are chosen freely. -/
  explored : ∀ w ∈ Exec.ways P.spec, ∃ cuts n ls,
    Exec.exec ((P.code helps).cutting cuts) n (Exec.Route.start (w.begin P N)) = .ok ls ∧
    (∀ l ∈ ls, l.Void ∨ l.state.need ≤ w.claim P) ∧ ∀ l ∈ ls, l.Settled P (w.doors P)
  /-- The constructors of the contracts that it creates can run under CREATE. -/
  kids : ∀ x ∈ P.children, Exec.Quiet x.2
  /-- Every table has a place in the storage, or an invariant determines it. -/
  complete : P.housed = true
  /-- The limits follow from the specification, and the storage and the invariants determine every value that they
  bound. -/
  limited : P.spec.Limited P.limits
  housed : ∀ l ∈ P.limits, P.houses l = true
  /-- The answers of its libraries follow from their bytes. -/
  aided : P.Aided helps

/-- A contract has to be right for all arguments. -/
abbrev Package.Checked (P : Package) : Prop := ∃ helps, P.CheckedFor [] helps

theorem Package.CheckedFor.checked {P : Package} {helps : List Exec.Help} (h : P.CheckedFor [] helps) : P.Checked := ⟨helps,h⟩

namespace Exec
open EVM World World.Execution
open World.Calls hiding data
open Sound (Own Routed account prior blockTime Creates)
variable [H : Hash] {P : Package} {N : Needs} {helps : List Help} {asked : List EVM.Bytes} {me : Address} {φ : Phase} {j : State} {f : World.Frame}
  {vs : List Talk} {p : Process}

omit H in
theorem open_wf [H : Hash] (e : Open.Entry P asked me j f φ) : (entryVal asked j f).WF := by
  refine ⟨e.sane.small,e.sane.value,by change f.value ≤ j.ledger.balance f.owner; rw [e.own.1]; exact e.funds,
    fun b => ?_,e.sane.data,fun _ => Nat.two_pow_pos 64,fun _ => Nat.two_pow_pos 256,fun _ k h => ?_,fun _ k h => ?_,
    fun _ => Nat.lt_of_le_of_lt (Sound.le_supply _ _) e.sane.ether⟩
  · cases b with
    | data => exact Nat.lt_trans e.sane.data (by decide)
    | code => exact e.sized _
    | reply => exact Nat.two_pow_pos 256
  · change j.ledger.state.current f.owner k < _
    rw [e.own.1]; exact e.at_.words k h
  · change j.ledger.state.transient f.owner k < _
    rw [e.own.1]; exact e.at_.brief k h

/-- The phase does not depend on the payment. -/
theorem whole_at (e : Open.Entry P asked me j f φ) : P.At asked (account me j) φ :=
  at_same e.at_ rfl rfl rfl fun _ => Nat.sub_le _ _

omit H in
/-- The lock as the machine sees it. -/
theorem lock_eq {σ : Val} (frame : σ.frame = f) (base : σ.base = j) (own : f.owner = me) {g : Nat}
    (guard : P.guard = some g) : P.lock (account me j) = σ.tstore 0 g := by
  unfold Package.lock
  rw [guard]
  change _ = (σ.base).ledger.state.transient σ.frame.owner g
  rw [frame,base,own]; rfl

/-- An entry either finds its way open and does what the specification says of
its tables, or it fails without a reason. -/
theorem entry_doors (cert : P.CheckedFor N helps) {w : Way} (e : Open.Entry P asked me j f φ) {σ : Val} (frame : σ.frame = f) (base : σ.base = j)
    (target : w.Meets P.spec f.data) :
    (φ ≠ .busy none ∧ ∃ s, P.Free (w.doors P) σ s ∧ P.flow (ctx j f) (Abi.input P.spec f.data) φ = P.entered σ s ∧
      Storage.Represents P.layout asked (σ.store 0) (P.cells s) ∧ P.Right (σ.buf .code) s) ∨
    (¬ P.Opens (w.doors P) σ ∧ P.flow (ctx j f) (Abi.input P.spec f.data) φ = .fail .empty) := by
  have store : σ.store 0 = (account me j).storage := by
    change σ.base.ledger.state.current σ.frame.owner = _; rw [frame,base,e.own.1]; rfl
  have tick : P.Ticks σ.base.ledger.state.timestamp.val := by rw [base]; exact e.tick
  have code : σ.buf .code = (account me j).code := by
    change σ.base.ledger.code σ.frame.codeAt = _; rw [frame,base,e.own.2]; rfl
  have fixed := e.at_.fixed
  have backs {s : Spec.State} (now : φ.state? = some s) : P.spec.Backs s (σ.balance 0 - σ.frame.value) := by
    have := e.at_.covered s now
    rw [Sound.prior_own e.own.1] at this
    change P.spec.Backs s (σ.base.ledger.balance σ.frame.owner - σ.frame.value)
    rw [frame,base,e.own.1]; exact this
  unfold Package.entered
  rw [store,code,frame,base]
  have here := (whole_at e).phase
  match φ with
  | .idle s =>
    refine .inl ⟨nofun,s,⟨fun g guard => ?_,fun _ => Open.Past.limits cert.limited cert.housed e.past e.at_,tick,backs rfl⟩,rfl,here.2.1,⟨here.2.2,e.at_.keyed _ rfl⟩,fixed _ rfl⟩
    rw [← lock_eq frame base e.own.1 guard,here.1]; exact List.mem_cons_self
  | .busy none =>
    refine .inr ⟨fun opens => ?_,rfl⟩
    cases guard : P.guard with
    | none => unfold Package.lock at here; rw [guard] at here; exact here.1 rfl
    | some g =>
      have mem := opens g guard
      rw [lock_eq frame base e.own.1 guard] at here
      rcases List.mem_cons.mp mem with zero | mem
      · exact here.1 zero
      split at mem
      · have hit := (List.mem_filter.mp mem).2
        rw [here.2] at hit; contradiction
      · contradiction
  | .busy (some W) =>
    cases guard : P.guard with
    | none => unfold Package.lock at here; rw [guard] at here; exact absurd rfl here.1
    | some g =>
      rw [lock_eq frame base e.own.1 guard] at here
      rcases doors_flow (σ := σ) (c := ctx j f) (by rw [frame]; exact target) guard here.1 here.2.1 with ⟨o,h⟩ | ⟨o,h⟩ <;>
        rw [frame] at h
      · exact .inl ⟨nofun,W.state,⟨o,fun rests => absurd (rests g guard) here.1,tick,backs rfl⟩,h,here.2.2.1,⟨here.2.2.2,e.at_.keyed _ rfl⟩,fixed _ rfl⟩
      · exact .inr ⟨o,h⟩

theorem entry_real (e : Open.Entry P asked me j f φ) : (ctx j f).Real :=
  ⟨f.sender.isLt,f.owner.isLt,e.sane.value,Nat.lt_of_le_of_lt (Sound.le_supply _ _) e.sane.ether,
    j.ledger.state.timestamp.isLt,by change _ ≤ j.ledger.balance f.owner; rw [e.own.1]; exact e.funds⟩

/-- Every state that this entry commits makes sense. -/
theorem kept_flow (ok : P.housed = true) (e : Open.Entry P asked me j f φ) :
    (P.flow (ctx j f) (Abi.input P.spec f.data) φ).Holds (P.Right (j.ledger.code me)) := by
  have real := entry_real e
  have here := e.at_.phase
  match φ with
  | .idle s => exact Package.right_enter ok real ⟨⟨here.2.2,e.at_.keyed _ rfl⟩,e.at_.fixed _ rfl⟩ _
  | .busy none => trivial
  | .busy (some W) =>
    have good : P.Right (j.ledger.code me) W.state := ⟨⟨here.2.2.2,e.at_.keyed _ rfl⟩,e.at_.fixed _ rfl⟩
    unfold Package.flow Package.turn Spec.reenter
    dsimp only
    split
    · exact Package.right_enter ok real good _
    · trivial

/-- What a leaf needs to know when its way is open. -/
theorem assumes (e : Open.Entry P asked me j f φ) {σ : Val} {l : Leaf} {s : Spec.State} (frame : σ.frame = f)
    (base : σ.base = j) (same : σ.asked = asked) (wf : σ.WF) (holds : l.state.holds σ)
    (asks : ∀ a ∈ l.state.asks, a.bytes σ ∈ σ.asked)
    (bare : σ.left = fun _ => 0) (stands : Storage.Represents P.layout asked (σ.store 0) (P.cells s)) (good : P.Right (σ.buf .code) s) :
    l.Assumes P σ s :=
  ⟨⟨wf,holds,asks,by rw [same]; exact e.safe,by unfold Package.Stands; rw [same,bare]; exact stands,by rw [base]; exact e.tick⟩,good.1.1,good.1.2,by rw [base,frame]; exact entry_real e,good.2⟩

/-- In every phase, a path that found its way closed owes nothing. -/
theorem owes (cert : P.CheckedFor N helps) {w : Way} (e : Open.Entry P asked me j f φ) (target : w.Meets P.spec f.data)
    {ls : List Leaf} (settled : ∀ l ∈ ls, l.Settled P (w.doors P)) :
    Pays ls (entryVal asked j f) ∧
      Shown P (P.flow (ctx j f) (Abi.input P.spec f.data) φ) ls (entryVal asked j f) := by
  have both {l : Leaf} (mem : l ∈ ls) {g : Owed} (owed : l.owed = some g) {σ : Val}
      (ag : Agree 1 (entryVal asked j f) σ) (wf : σ.WF) (holds : l.state.holds σ)
      (asks : ∀ a ∈ l.state.asks, a.bytes σ ∈ σ.asked) :
      ∃ s, P.flow (ctx j f) (Abi.input P.spec f.data) φ = P.entered σ s ∧ l.Assumes P σ s ∧
        P.Free (w.doors P) σ s ∧ l.Owes P (w.doors P) g := by
    have this := settled l mem
    unfold Leaf.Settled at this
    rw [owed] at this
    obtain ⟨open_,owes⟩ := this.resolve_left fun v => v σ wf holds
    have opens := l.free_opens open_ holds
    rcases entry_doors cert e ag.frame ag.base target with ⟨_,s,free,flow,stands,valid,fixed⟩ | ⟨no,_⟩
    · exact ⟨s,flow,assumes e ag.frame ag.base ag.asked wf holds asks ag.left stands ⟨valid,fixed⟩,free,owes⟩
    · exact absurd opens no
  refine ⟨?_,by change Spec.Flow.Holds (P.Right (j.ledger.code f.codeAt)) _; rw [e.own.2]; exact kept_flow cert.complete e,?_⟩
  · intro l mem g owed σ ag wf holds asks
    obtain ⟨s,_,known,opens,owes⟩ := both mem owed ag wf holds asks
    cases g with
    | window => trivial
    | start | round | bounds => exact owes σ s known opens
  · intro l mem owed σ ag wf holds asks past
    obtain ⟨s,flow,known,opens,owes⟩ := both mem owed ag wf holds asks
    rw [flow] at past ⊢
    exact owes σ s known opens past

/-- What is known at the end of any path. -/
structure Reaches (P : Package) (asked : List EVM.Bytes) (me : Address) (φ : Phase) (j : State) (f : World.Frame)
    (vs : List Talk) (p : Process) : Prop where
  now : (LocalCreate.step p = .halt .exception 0 ∧ f.gas < P.claim f.data + ((P.foreign vs).map Talk.used).sum) ∨ ∃ w c σ t all hot hs new, Way.Meets P.spec f.data w ∧ σ.frame = f ∧ σ.base = j ∧
    Setting P asked me φ c σ ∧
    Stage c (P.claim f.data) ((P.foreign vs).map Talk.used).sum all σ t p hot hs ∧
    (if hot then none else c.headAt t) = none ∧ t.sent = new.reverse ∧
    Tells P asked me φ (P.flow (ctx j f) (Abi.input P.spec f.data) φ) σ [] new (P.foreign vs) ∧
    Shown P (P.flow (ctx j f) (Abi.input P.spec f.data) φ) all σ ∧
    Past P σ (P.flow (ctx j f) (Abi.input P.spec f.data) φ) t.sent ∧
    (∀ i ∈ t.aids, σ.var i ≠ 0 → σ.reply i = [] → ∃ v ∈ vs, P.Deserted v) ∧
    (∀ own k, Alone me (σ.world t.outer) k own →
      Threads me j (P.foreign vs) (logged σ new ++ own) k) ∧
    (Talk.last j vs).ledger.code = (σ.world t.outer).ledger.code ∧ ∀ l ∈ all, l.Settled P (w.doors P)
  fed : Fed f.gas (P.claim f.data) P.spec.caps (P.foreign vs)

theorem reaches (cert : P.CheckedFor N helps) (needs : N.Hold P.spec f.data) (e : Open.Entry P asked me j f φ) (path : Open.Path asked (start j f) vs p)
    (fair : Open.Fairly me (P.rules asked me) vs) (served : P.Served vs) : Reaches P asked me φ j f vs p := by
  obtain ⟨w,mem,facts,claim,target,_⟩ := ways_cover P (entryVal asked j f)
  obtain ⟨cuts,n,ls,ok,bound,settled⟩ := cert.explored w mem
  have known : ∀ x ∈ P.known, x.holds (entryVal asked j f) := known_holds (open_wf e) fun free => by
    rcases entry_doors (σ := entryVal asked j f) cert e rfl rfl target with ⟨_,s,_,_,stands,valid⟩ | ⟨shut,_⟩
    · exact ⟨s,stands,valid.1.1⟩
    · exact absurd (fun _ some_ => nomatch free.symm.trans some_) shut
  have start_ := entry_rep (asked := asked) (j := j) (f := f) (left := fun _ => 0) (w.begin P N)
  have set : Setting P asked me φ ((P.code helps).cutting cuts) (entryVal asked j f) :=
    ⟨⟨e.own.1,e.own.2,e.at_,e.tick,rfl,e.sane.gas⟩,rfl,fun x h => (((P.text_for h).entire (h.1.trans (Code.ofHoles_size ..).symm)).facing _).cutting _,⟨helps,rfl,cert.aided⟩,cert.kids⟩
  obtain ⟨pays,shown⟩ := owes cert e target settled
  have stage : Stage ((P.code helps).cutting cuts) (P.claim f.data) 0 ls (entryVal asked j f) (Route.start (w.begin P N)) (start j f)
      false [] :=
    ⟨⟨n,ls,ok,fun _ m => m⟩,open_wf e,fun x m => (List.mem_append.mp m).elim (fun m => (List.mem_append.mp m).elim (Needs.given needs target.1 x) (known x)) (facts x),Nat.succ_pos 0,start_.toAt,Nat.le_refl _,Nat.le_refl _,Nat.le_refl _,nofun,
      Nat.succ_pos 0,rfl,.inl rfl,e.sized,fun _ c => c,e.sane.ether,rfl,rfl,fun l m => claim ▸ bound l m,.nil,nofun,pays,nofun⟩
  obtain ⟨⟨dead,low⟩ | ⟨_,σ,t,hot,hs,new,ag,_,stage,sent,tells,past,unmet,threads,coded⟩,fed⟩ := follow path stage set shown trivial fair served
  · exact ⟨.inl ⟨dead,by rw [Nat.zero_add] at low; exact low⟩,fed⟩
  obtain ⟨m,τ,u,hot,hs,ag',told,same,none_,stage⟩ := stage.land
  have sent' : u.sent = new.reverse := by rw [same.sent,sent]; exact List.append_nil _
  have scope (x) (mem : x ∈ new) : x.within m = true :=
    told.2.1 x (by rw [← same.sent,sent']; exact List.mem_reverse.mpr mem)
  refine ⟨.inr ⟨w,_,τ,u,ls,hot,hs,new,target,ag'.frame.trans ag.frame,ag'.base.trans ag.base,(set.agree ag).agree ag',
    by rw [Nat.zero_add] at stage; exact stage,none_,sent',ag'.tells nofun scope tells,(shown.agree ag).agree ag',
    by rw [same.sent]; exact ag'.past told.2.1 past,fun i mem => ?_,?_,by rw [same.outer,ag'.world _ told.1]; exact coded j rfl,settled⟩,fed⟩
  · rw [same.aids] at mem
    rw [ag'.var i (told.2.2 i mem),ag'.reply i (told.2.2 i mem)]
    exact (unmet i mem).resolve_left nofun
  rw [ag'.logged_all scope,same.outer,ag'.world _ told.1]
  exact threads

/-- Where a frame ends, a leaf says what it did. -/
theorem ends (cert : P.CheckedFor N helps) (needs : N.Hold P.spec f.data) (e : Open.Entry P asked me j f φ) (path : Open.Path asked (start j f) vs p)
    (fair : Open.Fairly me (P.rules asked me) vs) (served : P.Served vs) {x : Exit} {left : Nat}
    (act : LocalCreate.step p = .halt x left) :
    (x = .exception ∧ f.gas < P.claim f.data + ((P.foreign vs).map Talk.used).sum) ∨
    ∃ (w : Way) (σ : Val) (l : Leaf), w.Meets P.spec f.data ∧ σ.frame = f ∧ σ.base = j ∧ σ.asked = asked ∧ σ.left = (fun _ => 0) ∧
      σ.WF ∧ l.state.holds σ ∧
      At σ l.state p ∧ Kept σ l.state ∧ x = l.kind.exit (l.data.den σ) ∧
      Tells P asked me φ (P.flow (ctx j f) (Abi.input P.spec f.data) φ) σ [] l.calls (P.foreign vs) ∧
      Past P σ (P.flow (ctx j f) (Abi.input P.spec f.data) φ) l.state.sent ∧
      (∀ own k, Alone me (σ.world l.state.outer) k own → Threads me j (P.foreign vs) (logged σ l.calls ++ own) k) ∧
      (l.kind ≠ .fault → f.gas ≤ left + P.claim f.data + ((P.foreign vs).map Talk.used).sum) ∧
      ((σ.world l.state.outer).ledger.state.timestamp = j.ledger.state.timestamp ∧
        ∀ a, σ.codeSize l.state.outer a = 0 → (Talk.last j vs).ledger.code (Fin.ofNat _ a) = []) ∧
      l.state.outer = newest l.state.sent ∧
      (∀ i ∈ l.state.aids, (σ.var i = 0 → f.gas < P.claim f.data + ((P.foreign vs).map Talk.used).sum ∨ 1024 ≤ j.depth) ∧
        (σ.var i ≠ 0 → σ.reply i = [] → ∃ v ∈ vs, P.Deserted v)) ∧
      l.locked P (w.doors P) = true ∧ (l.held P (w.doors P) = true ∨ l.Fine P (w.doors P)) := by
  obtain ⟨⟨dead,low⟩ | ⟨w,c,σ,t,ls,hot,hs,new,target,frame,base,set,stage,none_,sent,tells,shown,past,unmet,threads,coded,good⟩,_⟩ :=
    reaches cert needs e path fair served
  · rw [dead] at act; cases act; exact .inl ⟨rfl,low⟩
  have low (h : σ.frame.gas < P.claim f.data + ((P.foreign vs).map Talk.used).sum) (s : LocalCreate.step p = .halt .exception 0) :
      x = .exception ∧ f.gas < P.claim f.data + ((P.foreign vs).map Talk.used).sum := by
    rw [s] at act
    cases act; exact ⟨rfl,frame ▸ h⟩
  have img := set.image stage.at_
  cases q : Storage.question p with
  | some b =>
    rcases stage.hashes img q none_ with ⟨s,h⟩ | ⟨r,s⟩
    · exact .inl (low h (fails s))
    · rw [Sound.step_known (by rw [s]; nofun),s] at act; contradiction
  | none =>
    obtain ⟨_,known,aided⟩ := set.world
    cases stage.turn set.toScene known aided set.kids img (by rw [q]; nofun) set.asks shown past none_ with
    | short s h => exact .inl (low h s)
    | make _ s => rw [s] at act; contradiction
    | go s => rw [Sound.step_known (by rw [s]; nofun),s] at act; contradiction
    | copy _ s => rw [Sound.step_known (by rw [s]; nofun),s] at act; contradiction
    | call _ s =>
      rcases s with s | ⟨_,_,s,_⟩ | ⟨_,s,_⟩ <;> rw [Sound.step_known (by rw [s]; nofun),s] at act <;> contradiction
    | aid _ s =>
      rcases s with s | ⟨_,_,s,_⟩ <;> rw [Sound.step_known (by rw [s]; nofun),s] at act <;> contradiction
    | @stop l _ mem ends_ holds here same s paid excused =>
      rw [Sound.step_known (by rw [s]; nofun),s] at act
      cases act
      have calls : l.calls = new := by unfold Leaf.calls; rw [same.sent,sent,List.reverse_reverse]
      have settled := (good l mem).resolve_left fun v => v σ stage.wf holds
      refine .inr ⟨w,σ,l,target,frame,base,set.asks,set.bare,stage.wf,holds,here,stage.kept.grow same.epoch same.brief,rfl,
        calls ▸ tells,same.sent ▸ past,
        by rw [calls,same.outer]; exact threads,fun h => frame ▸ paid h,⟨by rw [same.outer,← base]; exact stage.time,fun a none_ => by rw [coded]; exact stage.deserted (same.outer ▸ none_)⟩,
        by rw [same.outer,same.sent]; exact stage.tied,
        fun i mem => ⟨fun zero => by
          have why := (excused i mem).2 zero
          rw [frame,base] at why
          exact why,unmet i (same.aids ▸ mem)⟩,
        by rw [ends_] at settled; exact settled⟩

theorem acts (cert : P.CheckedFor N helps) (needs : N.Hold P.spec f.data) (e : Open.Entry P asked me j f φ) (path : Open.Path asked (start j f) vs p)
    (fair : Open.Fairly me (P.rules asked me) vs) (served : P.Served vs)
    (honest : P.Honest asked me P.says (P.flow (ctx j f) (Abi.input P.spec f.data) φ) (P.foreign vs)) {x : Exit} {left : Nat}
    (act : LocalCreate.step p = .halt x left) :
    ∃ ψ, P.Acts asked j f φ vs (close j p x left) ψ ∧ P.At asked (account me (close j p x left).pending) ψ := by
  have undone (no : x.success = false) : (close j p x left).pending = j := by unfold close; rw [no]; rfl
  have whole := whole_at e
  rcases ends cert needs e path fair served act with ⟨rfl,low⟩ |
    ⟨w,σ,l,target,frame,base,asks,bare,wf,holds,at_,kept,rfl,tells,past,threads,paid,⟨time,deserted⟩,tied,excused,locked,good⟩
  · exact ⟨φ,.short low rfl (undone rfl),by rw [undone rfl]; exact whole⟩
  have now : blockTime σ.base = blockTime j := by rw [base]
  rcases entry_doors cert e frame base target with ⟨phase,s,free,flow,stands,valid,fixed⟩ | ⟨shut,flow⟩
  case inr =>
    unfold Leaf.locked at locked
    cases guard : P.guard with
    | none => exact absurd (fun g h => by rw [guard] at h; contradiction) shut
    | some g =>
      rw [guard] at locked
      simp only [Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true] at locked
      obtain ⟨_,free | ⟨kind,empty⟩⟩ := locked
      · exact absurd (l.free_opens free holds) shut
      · rw [kind] at undone act ⊢
        refine ⟨_,.failed .empty 0 _ (.nil _) (.inl (by rw [flow]; exact .now)) ?_ (undone rfl) fun _ => paid (by rw [kind]; nofun),by rw [undone rfl]; exact whole⟩
        rw [Out.isEmpty_iff.mp empty]; rfl
  by_cases silent : l.quits P = true ∧ ∃ i ∈ l.state.aids, σ.var i = 0 ∨ σ.reply i = []
  · -- a library did not answer, or nobody was there
    obtain ⟨quits,i,mem,silent⟩ := silent
    have why : f.gas < P.claim f.data + ((P.foreign vs).map Talk.used).sum ∨ 1024 ≤ j.depth ∨ ∃ v ∈ vs, P.Deserted v := by
      by_cases zero : σ.var i = 0
      · exact ((excused i mem).1 zero).imp_right .inl
      · exact .inr (.inr ((excused i mem).2 zero (silent.resolve_left zero)))
    simp only [Leaf.quits,Bool.and_eq_true,Bool.not_eq_true',List.isEmpty_eq_false_iff,decide_eq_true_eq,Out.isEmpty_iff] at quits
    obtain ⟨⟨⟨asks,_⟩,kind⟩,data⟩ := quits
    have paid := paid (by rw [kind]; nofun)
    rw [kind] at undone ⊢
    exact ⟨φ,.unhelped asks why (by rw [data]; rfl) (undone rfl) paid,by rw [undone rfl]; exact whole⟩
  have obeys := (good.resolve_left fun held => l.held_shut held holds free.opens) σ s
    (assumes e frame base asks wf holds at_.links.asks bare stands ⟨valid,fixed⟩) free
    (fun q i m => ⟨fun z => silent ⟨q,i,m,.inl z⟩,fun z => silent ⟨q,i,m,.inr (List.eq_nil_of_length_eq_zero z)⟩⟩) (flow ▸ past)
    (by rw [← flow]; exact tells.sincere (.nil _) honest)
  have walk {n : Nat} {g : Spec.Flow} (h : Follows (P.entered σ s) ((l.heard σ).take n) g) :
      ∃ m, P.Walk asked f.owner (blockTime j) φ (P.flow (ctx j f) (Abi.input P.spec f.data) φ) ((P.foreign vs).take m) g := by
    rw [e.own.1,← now]
    obtain ⟨m,part⟩ := tells.take (n := n)
    exact ⟨m,part.walk (.nil _) (by rw [flow,List.map_take]; exact h)⟩
  unfold Leaf.Obeys at obeys
  dsimp only at obeys
  cases kind : l.kind with
  | fault =>
    rw [kind,frame] at obeys
    rw [kind] at undone
    rcases obeys with ⟨ro,writes⟩ | ⟨n,g,follows,fails⟩
    · exact ⟨_,.static ro writes rfl (undone rfl),by rw [undone rfl]; exact whole⟩
    · obtain ⟨n,walk⟩ := walk follows
      exact ⟨_,.failed .invalid n g walk (.inl fails) rfl (undone rfl) fun no => absurd rfl no,by rw [undone rfl]; exact whole⟩
  | reverted =>
    rw [kind] at obeys undone
    obtain ⟨why,n,g,follows,fails,data⟩ := obeys
    obtain ⟨n,walk⟩ := walk follows
    exact ⟨_,.failed why n g walk (fails.imp_right fun h => h.2.mono deserted) data (undone rfl) fun _ => paid (by rw [kind]; nofun),
      by rw [undone rfl]; exact whole⟩
  | returned =>
    rw [kind] at obeys
    obtain ⟨r,follows,data,logs,store,backs⟩ := obeys
    have links := at_.links
    have done_ : (close j p (Kind.exit .returned (l.data.den σ)) left).pending = p.journal := rfl
    have own : σ.frame.owner = me := by rw [frame]; exact e.own.1
    have tstore : σ.tstore 0 = j.ledger.state.transient me := by
      change σ.base.ledger.state.transient σ.frame.owner = _; rw [base,own]
    have brief : p.journal.ledger.state.transient me = j.ledger.state.transient me := by
      have t := links.tstore
      rw [own,kept.eq] at t
      rw [t,← tstore]
      unfold Leaf.locked at locked
      cases guard : P.guard with
      | none =>
        rw [guard] at locked
        rw [List.isEmpty_iff.mp locked]; rfl
      | some g =>
        rw [guard] at locked
        simp only [Bool.and_eq_true,Bool.or_eq_true,kind,decide_eq_true_eq] at locked
        exact l.restores_sound (locked.1.2.resolve_left (by decide)) locked.1.1 guard holds free.opens
    have stored : p.journal.ledger.state.current me = l.state.writes.over σ (σ.store l.state.epoch) := by
      have t := links.store
      rwa [own] at t
    refine ⟨_,.done r ?_ (by rw [← frame,← data]; rfl) ?_ ?_ ?_ (paid (by rw [kind]; nofun)),?_⟩
    · rw [e.own.1,← now]
      exact tells.walk (.nil _) (by rw [flow]; exact follows)
    · rw [done_,e.own.1,← own,← logs,own]
      refine threads _ _ ⟨links.code,links.balance,links.nonce,?_,fun a ne => links.others a (by rw [own]; exact ne),
        links.logs⟩
      rw [links.time,time,base]
    · rw [done_,e.own.1]; exact brief
    · have body := links.body
      rw [frame,base,e.own.2] at body
      rw [done_,e.own.1]; exact body
    · rw [done_]
      have code : (account me p.journal).code = j.ledger.code me := by
        have body := links.body
        rw [frame,base,e.own.2] at body
        exact body
      have image_ : P.Image (account me p.journal).code := by rw [code]; exact e.at_.code
      have mine : σ.buf .code = j.ledger.code me := by
        change σ.base.ledger.code σ.frame.codeAt = _; rw [base,frame,e.own.2]
      have words : ∀ k, k < modulus → (account me p.journal).storage k < modulus := fun k lt => by
        change p.journal.ledger.state.current me k < _
        rw [stored]; exact over_lt wf (wf.store _) _ k lt
      have small : ∀ k, k < modulus → (account me p.journal).transient k < modulus := fun k lt => by
        change p.journal.ledger.state.transient me k < _
        rw [brief]; exact e.at_.brief k lt
      have quiet : ∀ k, P.guard ≠ some k → (account me p.journal).transient k = 0 := fun k other => by
        change p.journal.ledger.state.transient me k = 0
        rw [brief]; exact e.at_.quiet k other
      have lock : P.lock (account me p.journal) = P.lock (account me j) := by
        unfold Package.lock
        split
        · rfl
        · exact congrFun brief _
      have stands : Storage.Represents P.layout asked (account me p.journal).storage (P.cells r.state) := by
        change Storage.Represents _ _ (p.journal.ledger.state.current me) _ _
        rw [stored,← asks,← bare]; exact store
      have backs : P.spec.Backs r.state (account me p.journal).balance := by
        rw [← tied] at backs
        change P.spec.Backs r.state (p.journal.ledger.balance me)
        rw [links.balance,← own]; exact backs
      have keeps := kept_flow cert.complete e
      rw [flow] at keeps past
      have good : P.Right (j.ledger.code me) r.state := follows.holds keeps fun x m some_ => by
        obtain ⟨y,mem,rfl⟩ := List.mem_map.mp m
        rw [← mine]; exact past.good y (List.mem_reverse.mp mem) some_
      have fixed : P.Fixed (account me p.journal).code r.state := by rw [code]; exact good.2
      have good := good.1
      have here := e.at_.phase
      match φ with
      | .idle _ => exact ⟨image_,fun _ e => by cases e; exact fixed,words,small,quiet,fun _ e => by cases e; exact good.2,⟨by rw [lock]; exact here.1,stands,good.1⟩,fun _ e => by cases e; exact backs⟩
      | .busy none => exact absurd rfl phase
      | .busy (some _) => exact ⟨image_,fun _ e => by cases e; exact fixed,words,small,quiet,fun _ e => by cases e; exact good.2,⟨by rw [lock]; exact here.1,by rw [lock]; exact here.2.1,stands,good.1⟩,fun _ e => by cases e; exact backs⟩

omit H in
/-- The certificate of a contract, with all its calls. -/
theorem _root_.Hence.Core.Package.Checked.frames (cert : P.Checked) : Open.Frames P := by
  obtain ⟨helps,cert⟩ := cert
  have needs (data : EVM.Bytes) := Needs.none P.spec data
  refine ⟨fun e path fair served honest act => acts cert (needs _) e path fair served honest act,?_,?_,
    fun e path fair served => (reaches cert (needs _) e path fair served).fed⟩
  · intro _ asked me j f φ vs p t e path fair served act
    obtain ⟨⟨dead,_⟩ | ⟨_,c,σ,s,ls,hot,hs,new,_,_,base,set,stage,none_,sent,tells,shown,past,_⟩,_⟩ := reaches cert (needs _) e path fair served
    · rw [dead] at act; contradiction
    have go := Sound.top_enter act
    obtain ⟨_,known,aided⟩ := set.world
    cases stage.turn set.toScene known aided set.kids (set.image stage.at_) (by rw [question_enter go]; nofun) set.asks
        shown past none_ with
    | short x => rw [act] at x; contradiction
    | make _ x => rw [act] at x; contradiction
    | stop _ _ _ _ _ x _ _ => rw [go] at x; contradiction
    | go x => rw [go] at x; contradiction
    | copy _ x => rw [go] at x; contradiction
    | @aid _ m _ _ _ x _ _ plain same phase =>
      have x : Action.enter t = .enter (ticket p m) := by
        rcases x with x | ⟨_,_,x,_⟩
        · exact go.symm.trans x
        · rw [go] at x; contradiction
      cases x
      refine ⟨fun own => ⟨same.symm.trans own,own ▸ Sound.enter_held go plain⟩,?_⟩
      rcases phase with x | ⟨_,x⟩
      · exact ⟨_,x,nofun⟩
      · exact ⟨_,x,fun _ h => .inl h⟩
    | @call _ _ m _ _ _ x _ _ _ _ _ _ _ plain same _ _ _ owner _ phase =>
      have x : Action.enter t = .enter (ticket p m) := by
        rcases x with x | ⟨_,_,x,_⟩ | ⟨_,x,_⟩
        · exact go.symm.trans x
        · rw [go] at x; contradiction
        · rw [go] at x; contradiction
      cases x
      refine ⟨fun own => ⟨same.symm.trans own,own ▸ Sound.enter_held go plain⟩,?_⟩
      rcases phase with ⟨_,x | ⟨_,x⟩⟩ | ⟨_,_,q,u,k,follows,_,_,x⟩
      · exact ⟨_,x,nofun⟩
      · exact ⟨_,x,fun _ h => .inl h⟩
      · have funds := (entered (entered_step go)).funds
        rw [owner] at funds
        refine ⟨_,x funds,fun t is => ?_⟩
        by_cases free : P.guard = none
        · -- the specification stands at this call, so it shows this state
          have walk := tells.walk (.nil _) (by rw [sent,List.reverse_reverse] at follows; exact follows)
          rw [base] at walk
          rw [Package.waiting_none free] at is
          cases is
          have shows := walk.shown .here
          match φ, e.at_, shows with
          | .idle v, _, shows => exact .inr ⟨free,v,rfl,shows⟩
          | .busy _, at_, _ => exact absurd free at_.guarded
        · rw [Package.waiting_some free] at is; cases is
  · intro _ asked me j f φ vs p e path fair served bad
    obtain ⟨⟨dead,_⟩ | ⟨_,c,σ,s,ls,hot,hs,new,_,_,_,set,stage,none_,_,_,shown,past,_⟩,_⟩ := reaches cert (needs _) e path fair served
    · rw [dead] at bad; contradiction
    have img := set.image stage.at_
    have known (h : step p ≠ .unsupported) : False := by
      rw [Sound.step_known h] at bad; exact h bad
    cases q : Storage.question p with
    | some b =>
      rcases stage.hashes img q none_ with ⟨x,_⟩ | ⟨_,x⟩ <;> exact known (by rw [x]; nofun)
    | none =>
      obtain ⟨_,seen,aided⟩ := set.world
      cases stage.turn set.toScene seen aided set.kids img (by rw [q]; nofun) set.asks shown past none_ with
      | short x => rw [x] at bad; contradiction
      | make _ x => rw [x] at bad; contradiction
      | stop _ _ _ _ _ x _ _ => exact known (by rw [x]; nofun)
      | go x => exact known (by rw [x]; nofun)
      | copy _ x => exact known (by rw [x]; nofun)
      | call _ x => rcases x with x | ⟨_,_,x,_⟩ | ⟨_,x,_⟩ <;> exact known (by rw [x]; nofun)
      | aid _ x => rcases x with x | ⟨_,_,x,_⟩ <;> exact known (by rw [x]; nofun)

end Exec
end Hence.Core
