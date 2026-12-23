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
theorem Follows.ends {V : Spec.State → Prop} {f : Spec.Flow} {xs : List Heard} (h : Follows f xs g) (e : f.Ends V) : g.Ends V := by
  induction h with
  | nil => exact e
  | call s _ _ ih => exact ih (e s _ (.inl rfl))

theorem Told.reply {x : Sent} {v : Talk} (h : Told P asked me φ σ x v) (q : Spec.Request)
    (meets : (x.heard σ).Meets q) : v.reply q = (x.heard σ).reply q := by
  obtain ⟨parent,result⟩ := v
  have answer := h.answer
  cases made : x.made with
  | some name =>
    rw [made] at answer
    obtain ⟨p,rest,e,top⟩ := answer
    cases e
    cases q with
    | call | send =>
      have none_ : x.made = none := meets.1
      rw [made] at none_; cases none_
    | create =>
      change (match p.cpu.stack with | [] | 0 :: _ => Spec.Reply.failed | a :: _ => .returned [a]) =
        if σ.var x.id = 0 then .failed else .returned [σ.var x.id]
      rw [top]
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
  rcases answer with ⟨e,no⟩ | ⟨t,b,e,ok,data,code⟩
  · cases e
    cases q with
    | call => exact (ite_eq_left (.inl no)).symm
    | send => exact (ite_eq_left no).symm
    | create => exact absurd rfl (plain _ _ _ _)
  · cases e
    have failed (bad : b.exit.success = false) : (x.heard σ).reply q = .failed := by
      rw [bad] at ok
      cases q with
      | call => exact ite_eq_left (.inl ok)
      | send => exact ite_eq_left ok
      | create => exact absurd rfl (plain _ _ _ _)
    change Abi.reply (b.pending.ledger.code t.child.codeAt) q b.exit = _
    obtain ⟨pending,exit,left,seen⟩ := b
    cases exit with
    | returned bs =>
      have ok : σ.var x.id = 1 := ok
      have code : σ.var (x.id+1) = (pending.ledger.code t.child.codeAt).length := code
      have data : σ.reply x.id = bs := data
      cases q with
      | call to v sig args trust =>
        unfold Abi.reply Heard.reply Sent.heard
        simp only [ok,code,data,List.length_eq_zero_iff,Nat.one_ne_zero,false_or]
      | send => unfold Abi.reply Heard.reply Sent.heard; simp only [ok,Nat.one_ne_zero,↓reduceIte]
      | create => exact absurd rfl (plain _ _ _ _)
    | reverted | exception | refused => rw [failed rfl]; cases q <;> rfl

/-- What the code asked for is what the talk was about. -/
theorem Told.sends {x : Sent} {v : Talk} (h : Told P asked me φ σ x v) (q : Spec.Request)
    (sends : (x.heard σ).Meets q) : P.Sends v q := by
  have asks := h.asks
  cases q with
  | call | send =>
    rw [show x.made = none from sends.1] at asks
    exact asks.trans sends.2.symm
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
theorem Tells.kept {says : Says} {f : Spec.Flow} (h : Tells P asked me φ σ xs vs) (honest : P.Honest says f vs) :
    Kept says f (xs.map (·.heard σ)) := by
  induction h generalizing f with
  | nil => exact .nil f
  | @cons x v xs vs head _ ih =>
    cases honest with
    | @call q k _ _ here rest =>
      intro sends
      have sent := head.sends q sends
      have same := head.reply q sends
      exact ⟨same ▸ here sent,fun s => same ▸ ih (rest sent s)⟩
    | over ends =>
      cases f with
      | call q w k => cases w with
        | none => exact absurd rfl (ends q k)
        | some => trivial
      | done | fail | stuck => trivial

theorem Tells.take {n : Nat} (h : Tells P asked me φ σ xs vs) : Tells P asked me φ σ (xs.take n) (vs.take n) := by
  induction h generalizing n with
  | nil => rw [List.take_nil,List.take_nil]; exact .nil
  | cons head _ ih => cases n with
    | zero => exact .nil
    | succ n => exact .cons head ih

theorem Tells.walk {now : Nat} {f : Spec.Flow} (h : Tells P asked me φ σ xs vs) (to : Follows f (xs.map (·.heard σ)) g) :
    P.Walk asked me now φ f vs g := by
  induction h generalizing f with
  | nil => cases to; exact .nil _
  | @cons x v xs vs head _ ih =>
    cases to with
    | @call q k _ _ _ s sends tail =>
      exact .shut s (head.sends q sends) head.phase (by rw [head.reply q sends]; exact ih tail)

omit H in
theorem lock_sound [Hash] {s : Sym} {g : Nat} {b : Bool} (small : g < modulus) (h : s.lock g = some b)
    (path : s.holds σ) : decide (σ.tstore 0 g ≠ 0) = b := by
  have e : (W.tsel 0 (.lit g)).den σ = σ.tstore 0 g := by
    simp only [W.den,Nat.mod_eq_of_lt small]
  obtain ⟨f,mem,h⟩ := List.exists_of_findSome?_eq_some h
  have holds := path f mem
  have fact {w : W} {b' : Bool} (d : w.den σ = σ.tstore 0 g) (h : (Fact.test w b').holds σ) :
      decide (σ.tstore 0 g ≠ 0) = b' := by
    cases b' <;> simp only [Fact.holds,d] at h <;> simp [h]
  split at h
  · next w b' =>
    split at h
    · next same => cases h; subst same; exact fact e holds
    split at h
    · next i _ =>
      split at h
      · next named => cases h; exact fact (w := .var i) ((path _ named).trans e) holds
      · contradiction
    · contradiction
  · contradiction

omit H in
theorem over_other [Hash] {ws : Writes} {g : Nat} {f : Nat → Nat} (h : ws.all (fun w => w.1.num? = some g) = true)
    {k : Nat} (ne : k ≠ g) : Writes.over σ ws f k = f k := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    simp only [List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at h
    change (if k = w.1.den σ then w.2.den σ else Writes.over σ ws f k) = _
    rw [num_den (ρ := σ) h.1,ite_eq_right ne]
    exact ih h.2

end Exec

/-- The runtime as the executor sees it. -/
def Package.code (P : Package) : Exec.Code := (Exec.Code.ofWhole P.runtime).facing ⟨P.guard,P.windows,P.children⟩

/-- What a package certificate supplies for a runtime that calls others. -/
structure Package.Checked (P : Package) : Prop where
  /-- Methods that stay open during a call are not supported yet. -/
  single : P.windows = []
  /-- The heads of loops are chosen freely. -/
  explored : ∀ w ∈ Exec.ways P.spec, ∃ cuts n ls,
    Exec.exec (P.code.cutting cuts) n (w.route P.spec).start = .ok ls ∧
    (∀ l ∈ ls, l.Void ∨ l.state.need ≤ w.claim P) ∧ ∀ l ∈ ls, l.Settled P
  /-- The constructors of the contracts that it creates can run under CREATE. -/
  kids : ∀ x ∈ P.children, Exec.Quiet x.2
  /-- The limits follow from the specification, and every value that they bound has a place in storage. -/
  limited : P.spec.Limited P.limits
  housed : ∀ l ∈ P.limits, P.houses l = true

namespace Exec
open EVM World World.Execution
open World.Calls hiding data
open Sound (Own Routed account blockTime Creates)
variable [H : Hash] {P : Package} {asked : List EVM.Bytes} {me : Address} {φ : Phase} {j : State} {f : World.Frame}
  {vs : List Talk} {p : Process}

omit H in
theorem open_wf [H : Hash] (e : Open.Entry P asked me j f φ) : (entryVal asked j f).WF := by
  refine ⟨e.sane.gas,e.sane.value,fun b => ?_,fun _ => Nat.two_pow_pos 256,fun _ k h => ?_,fun _ k h => ?_⟩
  · cases b with
    | data => exact e.sane.data
    | code => exact e.sized _
    | reply => exact Nat.two_pow_pos 256
  · change j.ledger.state.current f.owner k < _
    rw [e.own.1]; exact e.at_.words k h
  · change j.ledger.state.transient f.owner k < _
    rw [e.own.1]; exact e.at_.brief k h

omit H in
/-- The lock as the machine sees it. -/
theorem lock_eq {σ : Val} (frame : σ.frame = f) (base : σ.base = j) (own : f.owner = me) {g : Nat}
    (guard : P.guard = some g) : P.lock (account me j) = σ.tstore 0 g := by
  unfold Package.lock
  rw [guard]
  change _ = (σ.base).ledger.state.transient σ.frame.owner g
  rw [frame,base,own]; rfl

/-- In every phase, a path that found the lock open owes nothing. -/
theorem pays (cert : P.Checked) (e : Open.Entry P asked me j f φ) {ls : List Leaf} (settled : ∀ l ∈ ls, l.Settled P) : Pays ls (entryVal asked j f) := by
  intro l mem g owed σ ag wf holds asks
  have ⟨open_,owes⟩ : l.free P.guard = true ∧ l.Owes P g := by
    have := settled l mem
    unfold Leaf.Settled at this
    rwa [owed] at this
  have frame : σ.frame = f := ag.frame
  have base : σ.base = j := ag.base
  have same : σ.asked = asked := ag.asked
  match φ, e.at_ with
  | .busy (some w), at_ =>
    have := at_.phase.2.1
    rw [cert.single] at this; contradiction
  | .busy none, here =>
    have shut := here.phase.1
    cases guard : P.guard with
    | none => unfold Package.lock at shut; rw [guard] at shut; exact absurd rfl shut
    | some g =>
      rw [guard] at open_
      simp only [Leaf.free,Bool.and_eq_true,decide_eq_true_eq] at open_
      have := lock_sound open_.1 open_.2 holds
      rw [lock_eq frame base e.own.1 guard] at shut
      simp [shut] at this
  | .idle s, here =>
    obtain ⟨unlocked,stands,valid⟩ := here.phase
    refine owes σ s ⟨⟨wf,holds,asks,by rw [same]; exact e.safe,
      by rw [same,frame,base,e.own.1]; exact stands,by rw [base]; exact e.tick⟩,valid⟩ ⟨?_,Open.Past.limits cert.limited cert.housed e.past here⟩
    intro g guard
    rw [← lock_eq frame base e.own.1 guard]; exact unlocked

/-- What is known at the end of any path. -/
structure Reaches (P : Package) (asked : List EVM.Bytes) (me : Address) (φ : Phase) (j : State) (f : World.Frame)
    (vs : List Talk) (p : Process) : Prop where
  now : ∃ c σ t all hot hs new, σ.frame = f ∧ σ.base = j ∧ Setting P asked me φ c σ ∧
    Stage c (P.claim f.data) (vs.map Talk.used).sum all σ t p hot hs ∧
    (if hot then none else c.cutAt t.pc) = none ∧ t.sent = new.reverse ∧
    Tells P asked me φ σ new vs ∧ (∀ own k, Alone me (σ.world t.outer) k own →
      Threads me j vs (logged σ new ++ own) k) ∧ ∀ l ∈ all, l.Settled P
  fed : Fed f.gas (P.claim f.data) vs

theorem reaches (cert : P.Checked) (e : Open.Entry P asked me j f φ) (path : Open.Path asked (start j f) vs p)
    (fair : Open.Fairly me (P.rules asked me) vs) : Reaches P asked me φ j f vs p := by
  obtain ⟨w,mem,facts,claim⟩ := ways_cover P (entryVal asked j f)
  obtain ⟨cuts,n,ls,ok,bound,settled⟩ := cert.explored w mem
  have start_ := entry_rep (asked := asked) (j := j) (f := f) (w.route P.spec)
  have set : Setting P asked me φ (P.code.cutting cuts) (entryVal asked j f) :=
    ⟨⟨e.own.1,e.own.2,e.at_,e.tick⟩,rfl,((Code.ofWhole_self _).facing _).cutting _,rfl,cert.kids⟩
  have stage : Stage (P.code.cutting cuts) (P.claim f.data) 0 ls (entryVal asked j f) (w.route P.spec).start (start j f)
      false [] :=
    ⟨⟨n,ls,ok,fun _ m => m⟩,open_wf e,facts,Nat.succ_pos 0,start_.toAt,Nat.le_refl _,Nat.le_refl _,Nat.le_refl _,nofun,
      Nat.succ_pos 0,rfl,e.sized,rfl,fun l m => claim ▸ bound l m,.nil,nofun,pays cert e settled⟩
  obtain ⟨⟨_,σ,t,hot,hs,new,ag,_,stage,sent,tells,threads⟩,fed⟩ := follow path stage set fair
  obtain ⟨m,τ,u,hot,hs,ag',told,same,none_,stage⟩ := stage.land
  have sent : u.sent = new.reverse := by rw [same.sent,sent]; exact List.append_nil _
  have scope (x) (mem : x ∈ new) : x.within m = true :=
    told.2 x (by rw [← same.sent,sent]; exact List.mem_reverse.mpr mem)
  refine ⟨⟨_,τ,u,ls,hot,hs,new,ag'.frame.trans ag.frame,ag'.base.trans ag.base,(set.agree ag).agree ag',
    by rw [Nat.zero_add] at stage; exact stage,none_,sent,ag'.tells scope tells,?_,settled⟩,fed⟩
  rw [ag'.logged_all scope,same.outer,ag'.world _ told.1]
  exact threads

/-- Where a frame ends, a leaf says what it did. -/
theorem ends (cert : P.Checked) (e : Open.Entry P asked me j f φ) (path : Open.Path asked (start j f) vs p)
    (fair : Open.Fairly me (P.rules asked me) vs) {x : Exit} {left : Nat} (act : LocalCreate.step p = .halt x left) :
    (x = .exception ∧ f.gas < P.claim f.data + (vs.map Talk.used).sum) ∨
    ∃ (σ : Val) (l : Leaf), σ.frame = f ∧ σ.base = j ∧ σ.asked = asked ∧ σ.WF ∧ l.state.holds σ ∧
      At σ l.state p ∧ l.state.epoch = 0 ∧ x = l.kind.exit (l.data.den σ) ∧ Tells P asked me φ σ l.calls vs ∧
      (∀ own k, Alone me (σ.world l.state.outer) k own → Threads me j vs (logged σ l.calls ++ own) k) ∧
      (σ.world l.state.outer).ledger.state.timestamp = j.ledger.state.timestamp ∧
      l.locked P.guard = true ∧ (l.held P.guard = true ∨ l.Fine P) := by
  obtain ⟨⟨c,σ,t,ls,hot,hs,new,frame,base,set,stage,none_,sent,tells,threads,good⟩,_⟩ := reaches cert e path fair
  have low (h : σ.frame.gas < P.claim f.data + (vs.map Talk.used).sum) (s : LocalCreate.step p = .halt .exception 0) :
      x = .exception ∧ f.gas < P.claim f.data + (vs.map Talk.used).sum := by
    rw [s] at act
    cases act; exact ⟨rfl,frame ▸ h⟩
  have img := set.image stage.at_
  cases q : Storage.question p with
  | some b =>
    rcases stage.hashes img q none_ with ⟨s,h⟩ | ⟨r,s⟩
    · exact .inl (low h (fails s))
    · rw [Sound.step_known (by rw [s]; nofun),s] at act; contradiction
  | none =>
    cases stage.turn set.toScene set.known set.kids img (by rw [q]; nofun) none_ with
    | short s h => exact .inl (low h s)
    | make s => rw [s] at act; contradiction
    | go s => rw [Sound.step_known (by rw [s]; nofun),s] at act; contradiction
    | call s =>
      rcases s with s | ⟨_,_,s,_⟩ <;> rw [Sound.step_known (by rw [s]; nofun),s] at act <;> contradiction
    | @stop l _ mem ends_ holds here same s =>
      rw [Sound.step_known (by rw [s]; nofun),s] at act
      cases act
      have calls : l.calls = new := by unfold Leaf.calls; rw [same.sent,sent,List.reverse_reverse]
      refine .inr ⟨σ,l,frame,base,set.asks,stage.wf,holds,here,same.epoch.trans stage.first,rfl,calls ▸ tells,
        by rw [calls,same.outer]; exact threads,by rw [same.outer,← base]; exact stage.time,?_⟩
      have := good l mem
      unfold Leaf.Settled at this
      rwa [ends_] at this

theorem acts (cert : P.Checked) (e : Open.Entry P asked me j f φ) (path : Open.Path asked (start j f) vs p)
    (fair : Open.Fairly me (P.rules asked me) vs)
    (honest : P.Honest P.says (P.flow (ctx j f) (Abi.input P.spec f.data) φ) vs) {x : Exit} {left : Nat} (act : LocalCreate.step p = .halt x left) :
    ∃ ψ, P.Acts asked j f φ vs (close j p x left) ψ ∧ P.At asked (account me (close j p x left).pending) ψ := by
  have undone (no : x.success = false) : (close j p x left).pending = j := by unfold close; rw [no]; rfl
  rcases ends cert e path fair act with ⟨rfl,low⟩ | ⟨σ,l,frame,base,asks,wf,holds,at_,epoch,rfl,tells,threads,time,locked,good⟩
  · exact ⟨φ,.short low rfl (undone rfl),e.at_⟩
  match φ, e.at_, tells with
  | .busy (some w), at_, _ =>
    have := at_.phase.2.1
    rw [cert.single] at this; contradiction
  | .busy none, here, tells =>
    have shut := here.phase.1
    cases guard : P.guard with
    | none => unfold Package.lock at shut; rw [guard] at shut; exact absurd rfl shut
    | some g =>
      rw [guard] at locked
      simp only [Leaf.locked,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true] at locked
      obtain ⟨⟨small,_⟩,free | ⟨kind,empty⟩⟩ := locked
      · have := lock_sound small free holds
        rw [lock_eq frame base e.own.1 guard] at shut
        simp [shut] at this
      · rw [kind] at undone act ⊢
        refine ⟨_,.failed .empty 0 _ (.nil _) .now ?_ (undone rfl),by rw [undone rfl]; exact here⟩
        rw [List.isEmpty_iff.mp empty]; rfl
  | .idle s, here, tells =>
    obtain ⟨open_,stands,valid⟩ := here.phase
    have free : ¬ l.held P.guard = true := by
      intro held
      cases guard : P.guard with
      | none => rw [guard] at held; contradiction
      | some g =>
        rw [guard] at held
        simp only [Leaf.held,Bool.and_eq_true,decide_eq_true_eq] at held
        have := lock_sound held.1 held.2 holds
        rw [lock_eq frame base e.own.1 guard] at open_
        simp [open_] at this
    have obeys := (good.resolve_left free) σ s ⟨⟨wf,holds,at_.links.asks,by rw [asks]; exact e.safe,
      by rw [asks,frame,base,e.own.1]; exact stands,by rw [base]; exact e.tick⟩,valid⟩
      ⟨fun g guard => by rw [← lock_eq frame base e.own.1 guard]; exact open_,
        Open.Past.limits cert.limited cert.housed e.past here⟩
      (by unfold Leaf.Told Leaf.heard; rw [frame,base]; exact tells.kept honest)
    unfold Leaf.Obeys at obeys
    dsimp only at obeys
    rw [frame,base] at obeys
    cases kind : l.kind with
    | fault =>
      rw [kind] at obeys undone
      exact ⟨_,.static obeys.1 obeys.2 rfl (undone rfl),by rw [undone rfl]; exact here⟩
    | reverted =>
      rw [kind] at obeys undone
      obtain ⟨why,n,g,follows,fails,data⟩ := obeys
      exact ⟨_,.failed why n g (by rw [e.own.1]; exact tells.take.walk (List.map_take ▸ follows)) fails (by rw [← data]; rfl) (undone rfl),
        by rw [undone rfl]; exact here⟩
    | returned =>
      rw [kind] at obeys
      obtain ⟨r,follows,data,logs,store⟩ := obeys
      have links := at_.links
      have done_ : (close j p (Kind.exit .returned (l.data.den σ)) left).pending = p.journal := rfl
      have own : σ.frame.owner = me := by rw [frame]; exact e.own.1
      have tstore : σ.tstore 0 = j.ledger.state.transient me := by
        change σ.base.ledger.state.transient σ.frame.owner = _; rw [base,own]
      have brief : p.journal.ledger.state.transient me = j.ledger.state.transient me := by
        have t := links.tstore
        rw [own,epoch] at t
        rw [t,← tstore]
        unfold Leaf.locked at locked
        have still {ws : Writes} (h : ws.isEmpty = true) : Writes.over σ ws (σ.tstore 0) = σ.tstore 0 := by
          rw [List.isEmpty_iff.mp h]; rfl
        cases guard : P.guard with
        | none => rw [guard] at locked; exact still locked
        | some g =>
          rw [guard] at locked
          simp only [Bool.and_eq_true,Bool.or_eq_true,kind,decide_eq_true_eq] at locked
          rcases locked.1.2 with (h | h) | ⟨all,last⟩
          · exact absurd h (by decide)
          · exact still h
          · funext k
            by_cases same : k = g
            · subst same
              rw [latest_over last,← lock_eq frame base e.own.1 guard]; exact open_.symm
            · exact over_other all same
      have stored : p.journal.ledger.state.current me = l.state.writes.over σ (σ.store 0) := by
        have t := links.store
        rwa [own,epoch] at t
      refine ⟨_,.done r (by rw [e.own.1]; exact tells.walk follows) (by rw [← data]; rfl) ?_ ?_,?_⟩
      · rw [done_,← logs,e.own.1]
        refine threads _ _ ⟨links.code,links.balance,links.nonce,?_,fun a ne => links.others a (by rw [own]; exact ne),
          links.logs⟩
        rw [links.time,time,base]
      · rw [done_,e.own.1]; exact brief
      · rw [done_]
        refine ⟨?_,?_,?_,?_,?_,follows.ends (Spec.enter_ends valid)⟩
        · have body := links.body
          rw [frame,base,e.own.2] at body
          exact body.trans here.code
        · intro k lt
          change p.journal.ledger.state.current me k < _
          rw [stored]; exact over_lt wf (wf.store 0) _ k lt
        · intro k lt
          change p.journal.ledger.state.transient me k < _
          rw [brief]; exact here.brief k lt
        · have : P.lock (account me p.journal) = P.lock (account me j) := by
            unfold Package.lock
            split
            · rfl
            · exact congrFun brief _
          rw [this]; exact open_
        · change Storage.Represents _ _ (p.journal.ledger.state.current me) _
          rw [stored,← asks]; exact store

omit H in
/-- The certificate of a contract, with all its calls. -/
theorem _root_.Hence.Core.Package.Checked.frames (cert : P.Checked) : Open.Frames P := by
  refine ⟨fun e path fair honest act => acts cert e path fair honest act,?_,?_,fun e path fair => (reaches cert e path fair).fed⟩
  · intro _ asked me j f φ vs p t e path fair act
    obtain ⟨⟨c,σ,s,ls,hot,hs,new,_,_,set,stage,none_,_⟩,_⟩ := reaches cert e path fair
    have go := Sound.top_enter act
    cases stage.turn set.toScene set.known set.kids (set.image stage.at_) (by rw [question_enter go]; nofun) none_ with
    | short x => rw [act] at x; contradiction
    | make x => rw [act] at x; contradiction
    | stop _ _ _ _ _ x => rw [go] at x; contradiction
    | go x => rw [go] at x; contradiction
    | @call _ _ m _ _ x _ _ _ _ _ _ same _ _ _ phase =>
      have x : Action.enter t = .enter (ticket p m) := by
        rcases x with x | ⟨_,_,x,_⟩
        · exact go.symm.trans x
        · rw [go] at x; contradiction
      cases x
      refine ⟨fun own => same.symm.trans own,?_⟩
      rcases phase with x | ⟨_,x⟩
      · exact ⟨_,x,nofun⟩
      · exact ⟨_,x,fun _ h => h⟩
  · intro _ asked me j f φ vs p e path fair bad
    obtain ⟨⟨c,σ,s,ls,hot,hs,new,_,_,set,stage,none_,_⟩,_⟩ := reaches cert e path fair
    have img := set.image stage.at_
    have known (h : step p ≠ .unsupported) : False := by
      rw [Sound.step_known h] at bad; exact h bad
    cases q : Storage.question p with
    | some b =>
      rcases stage.hashes img q none_ with ⟨x,_⟩ | ⟨_,x⟩ <;> exact known (by rw [x]; nofun)
    | none =>
      cases stage.turn set.toScene set.known set.kids img (by rw [q]; nofun) none_ with
      | short x => rw [x] at bad; contradiction
      | make x => rw [x] at bad; contradiction
      | stop _ _ _ _ _ x => exact known (by rw [x]; nofun)
      | go x => exact known (by rw [x]; nofun)
      | call x => rcases x with x | ⟨_,_,x,_⟩ <;> exact known (by rw [x]; nofun)

end Exec
end Hence.Core
