import Hence.Core.Exec.Path
import Hence.Core.Exec.Package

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

/-! ### Conditions -/

namespace Exec
open EVM World World.Execution
open World.Calls hiding data

/-- What the specification makes of the answer to a call. The three parts are the
success flag, the returned data and the length of the target's code. -/
def Sent.reply (σ : Val) (x : Sent) : Spec.Request → Spec.Reply
  | .call _ _ sig _ _ =>
    if σ.var x.id = 0 ∨ σ.var (x.id+1) = 0 ∧ (σ.reply x.id = [] ∨ sig.outputs = []) then .failed
    else ((Abi.results sig.outputs (σ.reply x.id)).map .returned).getD .failed
  | .send .. => if σ.var x.id = 0 then .failed else .returned []
  | .create .. => .failed

/-- The calls of a path are the requests of a flow, in order. `g` is the rest
of the flow after them. All methods are closed during each call, so the state
that the specification continues with does not matter. -/
inductive Follows [Hash] (σ : Val) : Spec.Flow → List Sent → Spec.Flow → Prop
  | nil (g : Spec.Flow) : Follows σ g [] g
  | call {q : Spec.Request} {k : Spec.State → Spec.Reply → Spec.Flow} {x : Sent} {xs : List Sent} {g : Spec.Flow}
      (s : Spec.State) (sends : Abi.sent q = some (x.asks σ)) (tail : Follows σ (k s (x.reply σ q)) xs g) :
      Follows σ (.call q none k) (x :: xs) g

/-- The calls of a leaf in order. -/
def Leaf.calls (l : Leaf) : List Sent := l.state.sent.reverse

/-- `Fulfills` for a path with calls. -/
def Leaf.Obeys (P : Package) [Hash] (l : Leaf) (σ : Val) (s : Spec.State) : Prop :=
  let i := Abi.input P.spec σ.frame.data
  let flow := P.spec.enter s (ctx σ.base σ.frame) i
  match l.kind with
  | .fault => σ.frame.readOnly = true ∧ writes P.spec i = true
  -- The failure may be certain already after some of the calls.
  | .reverted => ∃ why n g, Follows σ flow (l.calls.take n) g ∧ g.Fails why ∧ l.data.den σ = Abi.failure P.spec why
  | .returned => ∃ r, Follows σ flow l.calls (.done r) ∧
      l.data.den σ = Abi.encode (Abi.outputs P.spec i) r.values ∧
      logged σ l.calls ++ l.state.logs.reverse.map (SLog.den σ) =
        r.logs.map (Abi.log P.spec σ.frame.owner.val) ∧
      Storage.Represents P.layout σ.asked (l.state.writes.over σ (σ.store 0)) (P.cells r.state)

/-- What is to be shown about a path of an entry between two calls of the
contract. Then the lock is open. -/
def Leaf.Fine (P : Package) (l : Leaf) : Prop :=
  ∀ [Hash] (σ : Val) (s : Spec.State), l.Assumes P σ s → (∀ g, P.guard = some g → σ.tstore 0 g = 0) → l.Obeys P σ s

/-- The path knows the lock: `some true` if it is taken. -/
def Sym.lock (g : Nat) (s : Sym) : Option Bool :=
  let e := W.tsel 0 (.lit g)
  s.path.findSome? fun f => match f with
    | .test w b => if w = e then some b else match w with
      | .var i => if .name i e ∈ s.path then some b else none
      | _ => none
    | _ => none

/-- Checked by computation. The lock is open again at the end, and nobody gets
past it while it is taken. -/
def Leaf.locked (guard : Option Nat) (l : Leaf) : Bool :=
  match guard with
  | none => l.state.twrites.isEmpty
  | some g => g < modulus && (l.kind != .returned || l.state.twrites.isEmpty ||
      l.state.twrites.all (fun w => w.1.num? = some g) && l.state.twrites.latest g = some 0) &&
    (l.state.lock g = some false || l.kind = .reverted && l.data.isEmpty)

/-- The path is only taken while the contract is locked. -/
def Leaf.held (guard : Option Nat) (l : Leaf) : Bool :=
  match guard with
  | none => false
  | some g => g < modulus && l.state.lock g = some true

/-! ### From conditions to the certificate -/

variable [H : Hash] {P : Package} {asked : List EVM.Bytes} {me : Address} {φ : Phase} {σ : Val} {l : Leaf}
  {xs : List Sent} {vs : List Talk} {g : Spec.Flow}

theorem Follows.ends {V : Spec.State → Prop} {f : Spec.Flow} (h : Follows σ f xs g) (e : f.Ends V) : g.Ends V := by
  induction h with
  | nil => exact e
  | call s _ _ ih => exact ih (e s _ (.inl rfl))

theorem Told.reply {x : Sent} {v : Talk} (h : Told P asked me φ σ x v) (q : Spec.Request) :
    v.reply q = x.reply σ q := by
  obtain ⟨parent,result⟩ := v
  rcases h.answer with ⟨e,no⟩ | ⟨t,b,e,ok,data,code⟩
  · cases e
    cases q with
    | call => exact (ite_eq_left (.inl no)).symm
    | send => exact (ite_eq_left no).symm
    | create => rfl
  · cases e
    have failed (bad : b.exit.success = false) : x.reply σ q = .failed := by
      rw [bad] at ok
      cases q with
      | call => exact ite_eq_left (.inl ok)
      | send => exact ite_eq_left ok
      | create => rfl
    change Abi.reply (b.pending.ledger.code t.child.codeAt) q b.exit = _
    obtain ⟨pending,exit,left,seen⟩ := b
    cases exit with
    | returned bs =>
      have ok : σ.var x.id = 1 := ok
      have code : σ.var (x.id+1) = (pending.ledger.code t.child.codeAt).length := code
      have data : σ.reply x.id = bs := data
      cases q with
      | call to v sig args trust =>
        unfold Abi.reply Sent.reply
        simp only [ok,code,data,List.length_eq_zero_iff,Nat.one_ne_zero,false_or]
      | send => unfold Abi.reply Sent.reply; simp only [ok,Nat.one_ne_zero,↓reduceIte]
      | create => rfl
    | reverted | exception | refused => rw [failed rfl]; cases q <;> rfl

theorem Tells.take {n : Nat} (h : Tells P asked me φ σ xs vs) : Tells P asked me φ σ (xs.take n) (vs.take n) := by
  induction h generalizing n with
  | nil => rw [List.take_nil,List.take_nil]; exact .nil
  | cons head _ ih => cases n with
    | zero => exact .nil
    | succ n => exact .cons head ih

theorem Tells.walk {now : Nat} {f : Spec.Flow} (h : Tells P asked me φ σ xs vs) (to : Follows σ f xs g) :
    P.Walk asked me now φ f vs g := by
  induction h generalizing f with
  | nil => cases to; exact .nil _
  | @cons x v xs vs head _ ih =>
    cases to with
    | @call q k _ _ _ s sends tail =>
      refine .shut s ?_ head.phase (by rw [head.reply q]; exact ih tail)
      cases q with
      | call | send => exact head.asks.trans sends.symm
      | create => cases sends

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
def Package.code (P : Package) : Exec.Code := (Exec.Code.ofBytes P.runtime).facing ⟨P.guard,P.windows⟩

/-- What a package certificate supplies for a runtime that calls others. -/
structure Package.Checked (P : Package) : Prop where
  /-- Methods that stay open during a call are not supported yet. -/
  single : P.windows = []
  explored : ∀ w ∈ Exec.ways P.spec, ∃ n ls, Exec.exec P.code n (w.route P.spec).start = .ok ls ∧
    (∀ l ∈ ls, l.Void ∨ l.state.need ≤ w.claim P) ∧ (∀ l ∈ ls, l.locked P.guard = true) ∧
    ∀ l ∈ ls, l.held P.guard = true ∨ l.Fine P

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

/-- What is known at the end of any path. -/
structure Reaches (P : Package) (asked : List EVM.Bytes) (me : Address) (φ : Phase) (j : State) (f : World.Frame)
    (vs : List Talk) (p : Process) : Prop where
  now : ∃ σ t ls new, σ.frame = f ∧ σ.base = j ∧ Setting P asked me φ P.code σ ∧
    Stage P.code (P.claim f.data) (vs.map Talk.used).sum σ t p ls ∧ t.sent = new.reverse ∧
    Tells P asked me φ σ new vs ∧ (∀ own k, Alone me (σ.world t.outer) k own →
      Threads me j vs (logged σ new ++ own) k) ∧
    ∀ l ∈ ls, l.locked P.guard = true ∧ (l.held P.guard = true ∨ l.Fine P)
  fed : Fed f.gas (P.claim f.data) vs

theorem reaches (cert : P.Checked) (e : Open.Entry P asked me j f φ) (path : Open.Path asked (start j f) vs p)
    (fair : Open.Fairly me (P.rules asked me) vs) : Reaches P asked me φ j f vs p := by
  obtain ⟨w,mem,facts,claim⟩ := ways_cover P (entryVal asked j f)
  obtain ⟨n,ls,ok,bound,locks,good⟩ := cert.explored w mem
  have start_ := entry_rep (asked := asked) (j := j) (f := f) (w.route P.spec)
  have set : Setting P asked me φ P.code (entryVal asked j f) :=
    ⟨⟨e.own.1,e.own.2,e.at_,e.tick⟩,rfl,(Code.ofBytes_self _).facing _,rfl⟩
  have stage : Stage P.code (P.claim f.data) 0 (entryVal asked j f) (w.route P.spec).start (start j f) ls :=
    ⟨⟨n,ok⟩,open_wf e,facts,Nat.succ_pos 0,start_.toAt,Nat.le_refl _,Nat.le_refl _,Nat.le_refl _,nofun,
      Nat.succ_pos 0,rfl,e.sized,rfl,fun l m => claim ▸ bound l m⟩
  obtain ⟨⟨σ,t,ls',new,ag,_,sub,stage,sent,tells,threads⟩,fed⟩ := follow path stage set fair
  refine ⟨⟨σ,t,ls',new,ag.frame,ag.base,set.agree ag,by rw [Nat.zero_add] at stage; exact stage,
    by rw [sent]; exact List.append_nil _,tells,threads,fun l m => ⟨locks l (sub l m),good l (sub l m)⟩⟩,fed⟩

omit H in
/-- The lock as the machine sees it. -/
theorem lock_eq {σ : Val} (frame : σ.frame = f) (base : σ.base = j) (own : f.owner = me) {g : Nat}
    (guard : P.guard = some g) : P.lock (account me j) = σ.tstore 0 g := by
  unfold Package.lock
  rw [guard]
  change _ = (σ.base).ledger.state.transient σ.frame.owner g
  rw [frame,base,own]; rfl

/-- Where a frame ends, a leaf says what it did. -/
theorem ends (cert : P.Checked) (e : Open.Entry P asked me j f φ) (path : Open.Path asked (start j f) vs p)
    (fair : Open.Fairly me (P.rules asked me) vs) {x : Exit} {left : Nat} (act : LocalCreate.step p = .halt x left) :
    (x = .exception ∧ f.gas < P.claim f.data + (vs.map Talk.used).sum) ∨
    ∃ (σ : Val) (l : Leaf), σ.frame = f ∧ σ.base = j ∧ σ.asked = asked ∧ σ.WF ∧ l.state.holds σ ∧
      At σ l.state p ∧ l.state.epoch = 0 ∧ x = l.kind.exit (l.data.den σ) ∧ Tells P asked me φ σ l.calls vs ∧
      (∀ own k, Alone me (σ.world l.state.outer) k own → Threads me j vs (logged σ l.calls ++ own) k) ∧
      (σ.world l.state.outer).ledger.state.timestamp = j.ledger.state.timestamp ∧
      l.locked P.guard = true ∧ (l.held P.guard = true ∨ l.Fine P) := by
  obtain ⟨⟨σ,t,ls,new,frame,base,set,stage,sent,tells,threads,good⟩,_⟩ := reaches cert e path fair
  have low (h : σ.frame.gas < P.claim f.data + (vs.map Talk.used).sum) (s : step p = .halt .exception 0) :
      x = .exception ∧ f.gas < P.claim f.data + (vs.map Talk.used).sum := by
    rw [Sound.step_known (by rw [s]; nofun),s] at act
    cases act; exact ⟨rfl,frame ▸ h⟩
  have img := set.image stage.at_
  cases q : Storage.question p with
  | some b =>
    rcases stage.hashes img q with ⟨s,h⟩ | ⟨r,s⟩
    · exact .inl (low h s)
    · rw [Sound.step_known (by rw [s]; nofun),s] at act; contradiction
  | none =>
    cases stage.turn set.toScene set.known img (by rw [q]; nofun) with
    | short s h => exact .inl (low h s)
    | go s => rw [Sound.step_known (by rw [s]; nofun),s] at act; contradiction
    | call s =>
      rcases s with s | ⟨_,_,s,_⟩ <;> rw [Sound.step_known (by rw [s]; nofun),s] at act <;> contradiction
    | @stop l _ mem holds here same s =>
      rw [Sound.step_known (by rw [s]; nofun),s] at act
      cases act
      have calls : l.calls = new := by unfold Leaf.calls; rw [same.sent,sent,List.reverse_reverse]
      exact .inr ⟨σ,l,frame,base,set.asks,stage.wf,holds,here,same.epoch.trans stage.first,rfl,calls ▸ tells,
        by rw [calls,same.outer]; exact threads,by rw [same.outer,← base]; exact stage.time,good l mem⟩

theorem acts (cert : P.Checked) (e : Open.Entry P asked me j f φ) (path : Open.Path asked (start j f) vs p)
    (fair : Open.Fairly me (P.rules asked me) vs) {x : Exit} {left : Nat} (act : LocalCreate.step p = .halt x left) :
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
      fun g guard => by rw [← lock_eq frame base e.own.1 guard]; exact open_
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
      exact ⟨_,.failed why n g (by rw [e.own.1]; exact tells.take.walk follows) fails (by rw [← data]; rfl) (undone rfl),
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
  refine ⟨fun e path fair act => acts cert e path fair act,?_,?_,fun e path fair => (reaches cert e path fair).fed⟩
  · intro _ asked me j f φ vs p t e path fair act
    obtain ⟨⟨σ,s,ls,new,_,_,set,stage,_⟩,_⟩ := reaches cert e path fair
    have go := Sound.top_enter act
    cases stage.turn set.toScene set.known (set.image stage.at_) (by rw [question_enter go]; nofun) with
    | short x => rw [go] at x; contradiction
    | stop _ _ _ _ x => rw [go] at x; contradiction
    | go x => rw [go] at x; contradiction
    | @call _ _ m _ x _ _ _ _ _ _ same _ _ _ phase =>
      have x : Action.enter t = .enter (ticket p m) := by
        rcases x with x | ⟨_,_,x,_⟩
        · exact go.symm.trans x
        · rw [go] at x; contradiction
      cases x
      refine ⟨fun own => same.symm.trans own,?_⟩
      rcases phase with x | ⟨_,x⟩
      · exact ⟨_,x⟩
      · exact ⟨_,x⟩
  · intro _ asked me j f φ vs p e path fair bad
    obtain ⟨⟨σ,s,ls,new,_,_,set,stage,_⟩,_⟩ := reaches cert e path fair
    have img := set.image stage.at_
    have known (h : step p ≠ .unsupported) : False := by
      rw [Sound.step_known h] at bad; exact h bad
    cases q : Storage.question p with
    | some b =>
      rcases stage.hashes img q with ⟨x,_⟩ | ⟨_,x⟩ <;> exact known (by rw [x]; nofun)
    | none =>
      cases stage.turn set.toScene set.known img (by rw [q]; nofun) with
      | short x => exact known (by rw [x]; nofun)
      | stop _ _ _ _ x => exact known (by rw [x]; nofun)
      | go x => exact known (by rw [x]; nofun)
      | call x => rcases x with x | ⟨_,_,x,_⟩ <;> exact known (by rw [x]; nofun)

end Exec
end Hence.Core
