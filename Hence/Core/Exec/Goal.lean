import Hence.Core.Exec.Lower
import Hence.Core.Exec.Heard

/-! The conditions left for the prover. They speak about calldata words, table
reads and the flow of one method. Slots, hashes and memory are gone. -/
namespace Hence.Core
open EVM World World.Execution

/-- Decidable sanity of the untrusted layout data. -/
def Package.sane (P : Package) : Bool :=
  P.layout.check && decide (P.places.map (·.1)).Nodup && Abi.static P.spec

namespace Exec

structure Read where
  term : W
  table : String
  keys : List W
  deriving Repr, DecidableEq

structure Row where
  table : String
  keys : List W
  value : W
  deriving Repr, DecidableEq

/-- `same` rewrites a comparison of two slots into one of their keys. -/
structure Lowered where
  reads : List Read
  same : List (W × W)
  writes : List Row
  /-- The tables of single words. -/
  words : List String
  deriving Repr, DecidableEq

def W.hashes : W → Bool
  | .hash _ => true
  | .un _ a => a.hashes
  | .bin _ a b => a.hashes || b.hashes
  | _ => false

/-- Storage reads and slot comparisons inside a term. -/
def W.parts : W → List W
  | .un _ a => a.parts
  | .bin .eq a b =>
    (if a.hashes || b.hashes then [.bin .eq a b] else []) ++ a.parts ++ b.parts
  | .bin _ a b | .cons a b => a.parts ++ b.parts
  | .mulmod a b m | .ite a b m => a.parts ++ b.parts ++ m.parts
  | .sel e k => .sel e k :: k.parts
  | .tsel _ k | .hash k => k.parts
  | _ => []

def Mem.terms (m : Mem) : List W := m.filterMap fun c => match c.src with | .word w => some w | _ => none

def Leaf.terms (l : Leaf) : List W :=
  l.state.path.flatMap (fun | .test w _ => [w] | .name _ w => [w] | .law _ ws => ws | _ => []) ++
  l.state.writes.flatMap (fun (k,v) => [k,v]) ++
  l.state.logs.flatMap (fun g => g.topics ++ Mem.terms g.data) ++ Mem.terms l.data ++
  match l.owed with
  | some (.start _ now) => now
  | some (.round _ now before _) => now ++ before
  | none => []

def keysEqual : List W → List W → W
  | [], [] => .lit 1
  | [a], [b] => .bin .eq a b
  | a :: as, b :: bs => .bin .and (.bin .eq a b) (keysEqual as bs)
  | _, _ => .lit 0

def tableAt (P : Package) (c : Spot) : Option String :=
  (P.places.find? fun p => p.2.entry = c.entry ∧ p.2.field = c.field).map (·.1)

section
variable (P : Package) (l : Leaf)

def Leaf.spot (k : W) : Option (Spot × String) := do
  let c ← spotOf P.layout l.state.path l.state.asks k
  return (c,← tableAt P c)

def Leaf.read (t : W) : Except String (Option Read) :=
  match t with
  | .sel 0 k => match l.spot P k with
    | some (c,name) => .ok (some ⟨t,name,c.keys⟩)
    | none => .error s!"pc {l.state.pc}: read outside the layout"
  | _ => .ok none

def Leaf.compare (t : W) : Option (W × W) :=
  match t with
  | .bin .eq a b => do
    let (c,_) ← l.spot P a
    let (d,_) ← l.spot P b
    return (t,if c.entry = d.entry ∧ c.field = d.field then keysEqual c.keys d.keys else .lit 0)
  | _ => none

def Leaf.row : W × W → Except String Row
  | (k,v) => match l.spot P k with
    | some (c,name) => .ok ⟨name,c.keys,v⟩
    | none => .error s!"pc {l.state.pc}: write outside the layout"

/-- The tables that live in a slot of their own. -/
def _root_.Hence.Core.Package.words : List String :=
  P.places.filterMap fun (t,p) => match P.layout.entries[p.entry]? with
    | some (.scalar slots) =>
      if p.field < slots.length ∧ tableAt P ⟨p.entry,[],p.field⟩ = some t then some t else none
    | _ => none

def Leaf.lower : Except String Lowered := do
  let parts := (l.terms.flatMap W.parts).eraseDups
  let reads ← parts.mapM (l.read P)
  let writes ← l.state.writes.mapM (l.row P)
  return ⟨reads.filterMap id,parts.filterMap (l.compare P),writes,P.words⟩
end

variable [H : Hash] {σ : Val} {P : Package} {l : Leaf} {s : Spec.State}

/-- The tables after the writes of a leaf, latest first. -/
def post (σ : Val) (rows : List Row) (s : Spec.State) : Spec.State :=
  rows.foldr (fun r s t ks => if t = r.table ∧ ks = r.keys.map (W.den σ) then r.value.den σ else s t ks) s

theorem Leaf.spot_is (h : l.Placed P σ s) {k : W} {c : Spot} {t : String}
    (e : l.spot P k = some (c,t)) : c.Is P.layout σ k ∧ tableAt P c = some t := by
  simp only [Leaf.spot,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq,Prod.mk.injEq] at e
  obtain ⟨d,hd,u,hu,rfl,rfl⟩ := e
  exact ⟨spotOf_is h.wf h.path h.asks hd,hu⟩

omit H in
theorem cells_at [Hash] {c : Spot} {t : String} (h : tableAt P c = some t) (s : Spec.State) :
    P.cells s (c.cell σ) = s t (c.keys.map (W.den σ)) := by
  simp only [tableAt,Option.map_eq_some_iff] at h
  obtain ⟨p,find,rfl⟩ := h
  have find : (P.places.find? fun p => p.2.entry = (c.cell σ).entry ∧ p.2.field = (c.cell σ).field) =
    some p := find
  unfold Package.cells
  rw [find]
  rfl

theorem read_den (h : l.Placed P σ s) {k : W} {c : Spot} {t : String}
    (e : l.spot P k = some (c,t)) : (W.sel 0 k).den σ = s t (c.keys.map (W.den σ)) := by
  have ⟨i,at_⟩ := l.spot_is h e
  rw [← cells_at (σ := σ) at_ s,W.den,← i.slot]
  exact h.stands.read i.valid i.asked

theorem keysEqual_den (as bs : List W) :
    (keysEqual as bs).den σ = flag (as.map (W.den σ) = bs.map (W.den σ)) := by
  fun_induction keysEqual with
  | case1 => rfl
  | case2 a b => exact flag_congr (by simp)
  | case3 a as b bs _ ih =>
    rw [W.den,Bin.eval,ih,W.den,Bin.eval]
    unfold flag
    by_cases x : a.den σ = b.den σ <;> by_cases y : as.map (W.den σ) = bs.map (W.den σ) <;> simp [x,y]
  | case4 as bs h1 h2 h3 =>
    refine ((flag_congr (q := False) (iff_false_intro fun e => ?_)).trans rfl).symm
    cases as <;> cases bs
    · exact h1 rfl rfl
    · cases e
    · cases e
    · exact h3 _ _ _ _ rfl rfl

theorem compare_den (sane : P.sane = true) (h : l.Placed P σ s) {t : W} {e : W × W}
    (ok : l.compare P t = some e) : e.1.den σ = e.2.den σ := by
  simp only [Package.sane,Bool.and_eq_true] at sane
  unfold Leaf.compare at ok
  split at ok
  · next a b =>
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
    obtain ⟨⟨c,_⟩,hc,⟨d,_⟩,hd,rfl⟩ := ok
    have ⟨i,_⟩ := l.spot_is h hc
    have ⟨j,_⟩ := l.spot_is h hd
    have iff := Storage.Layout.slot_eq_iff sane.1.1 h.safe i.valid j.valid i.asked j.asked
    rw [i.slot,j.slot] at iff
    dsimp only
    split
    · next same =>
      rw [keysEqual_den]
      refine flag_congr (iff.trans ?_)
      simp [Spot.cell,same]
    · next differ =>
      refine (flag_congr (q := False) ?_).trans rfl
      rw [iff]
      refine iff_false_intro fun e => differ ?_
      exact ⟨congrArg Storage.Cell.entry e,congrArg Storage.Cell.field e⟩
  · contradiction

omit H in
private theorem place_unique {ps : List (String × Place)} (nd : (ps.map (·.1)).Nodup)
    {p q : String × Place} (hp : p ∈ ps) (hq : q ∈ ps) (e : p.1 = q.1) : p = q := by
  induction ps with
  | nil => cases hp
  | cons x xs ih =>
    simp only [List.map_cons,List.nodup_cons,List.mem_map,not_exists,not_and] at nd
    rcases List.mem_cons.mp hp with a | a <;> rcases List.mem_cons.mp hq with b | b
    · exact a.trans b.symm
    · exact absurd (a ▸ e.symm) (nd.1 q b)
    · exact absurd (b ▸ e) (nd.1 p a)
    · exact ih nd.2 a b

theorem cells_update (nd : (P.places.map (·.1)).Nodup) {c : Spot} {t : String}
    (h : tableAt P c = some t) (s : Spec.State) (v : Nat) :
    Storage.update (P.cells s) (c.cell σ) v =
      P.cells (fun u ks => if u = t ∧ ks = c.keys.map (W.den σ) then v else s u ks) := by
  funext d
  unfold Storage.update
  simp only [tableAt,Option.map_eq_some_iff] at h
  obtain ⟨p,find,rfl⟩ := h
  by_cases e : d = c.cell σ
  · subst e
    have find : (P.places.find? fun p => p.2.entry = (c.cell σ).entry ∧ p.2.field = (c.cell σ).field) =
      some p := find
    rw [ite_eq_left rfl]
    unfold Package.cells
    rw [find]
    exact (ite_eq_left ⟨rfl,rfl⟩).symm
  · rw [ite_eq_right e]
    simp only [Package.cells]
    split
    · next u q find' =>
      refine (ite_eq_right fun hit => e ?_).symm
      have hp := List.mem_of_find?_eq_some find
      have hq := List.mem_of_find?_eq_some find'
      have := place_unique nd hq hp hit.1
      subst this
      have a := List.find?_some find
      have b := List.find?_some find'
      simp only [decide_eq_true_eq] at a b
      obtain ⟨d1,d2,d3⟩ := d
      simp only [Spot.cell] at a b hit ⊢
      simp only [Storage.Cell.mk.injEq]
      exact ⟨b.1.symm.trans a.1,hit.2,b.2.symm.trans a.2⟩
    · rfl

theorem rows_stand (sane : P.sane = true) (h : l.Placed P σ s) {ws : Writes} {rows : List Row}
    (ok : ws.mapM (l.row P) = .ok rows) :
    Storage.Represents P.layout σ.asked (ws.over σ (σ.store 0)) (P.cells (post σ rows s)) := by
  have sane' := sane
  simp only [Package.sane,Bool.and_eq_true,decide_eq_true_eq] at sane
  induction ws generalizing rows with
  | nil => cases ok; exact h.stands
  | cons w ws ih =>
    obtain ⟨k,v⟩ := w
    simp only [List.mapM_cons,bind,Except.bind,pure,Except.pure] at ok
    split at ok
    · contradiction
    next row hr =>
    split at ok <;> cases ok
    next rest ht =>
    unfold Leaf.row at hr
    dsimp only at hr
    split at hr <;> cases hr
    next c t e =>
    have ⟨i,at_⟩ := l.spot_is h e
    have base := ih ht
    have := base.write sane.1.1 h.safe i.valid i.asked (v.den σ)
    rw [i.slot,cells_update sane.1.2 at_] at this
    exact this

/-- The facts a condition may use besides the path. -/
structure Lowered.Holds (L : Lowered) (σ : Val) (s : Spec.State) : Prop where
  reads : ∀ r ∈ L.reads, r.term.den σ = s r.table (r.keys.map (W.den σ))
  same : ∀ e ∈ L.same, e.1.den σ = e.2.den σ
  small : ∀ t ∈ L.words, s t [] < modulus

omit H in
private theorem mapM_mem {α β : Type} {f : α → Except String β} {xs : List α} {ys : List β}
    (h : xs.mapM f = .ok ys) {y : β} (m : y ∈ ys) : ∃ x ∈ xs, f x = .ok y := by
  induction xs generalizing ys with
  | nil => cases h; cases m
  | cons x xs ih =>
    simp only [List.mapM_cons,bind,Except.bind,pure,Except.pure] at h
    split at h
    · contradiction
    next z hz =>
    split at h <;> cases h
    next zs hs =>
    rcases List.mem_cons.mp m with rfl | m
    · exact ⟨x,List.mem_cons_self,hz⟩
    · obtain ⟨u,mu,hu⟩ := ih hs m
      exact ⟨u,List.mem_cons_of_mem _ mu,hu⟩

theorem words_small (wf : P.layout.WellFormed) (h : l.Placed P σ s) {t : String} (m : t ∈ P.words) : s t [] < modulus := by
  obtain ⟨⟨u,p⟩,_,e⟩ := List.mem_filterMap.mp m
  dsimp only at e
  split at e
  · next slots at_ =>
    split at e
    · next ok =>
      cases e
      have cell := cells_at (σ := σ) ok.2 s
      have valid : P.layout.Valid ⟨p.entry,[],p.field⟩ := ⟨_,at_,rfl,ok.1⟩
      have here := h.stands.read valid (fun b hb => by
        unfold Storage.Layout.preimage at hb
        dsimp only at hb
        rw [at_] at hb; cases hb)
      have low := h.wf.store 0 _ (Storage.Layout.slot_lt wf valid)
      change s t (([] : List W).map (W.den σ)) < _
      rw [← cell]
      exact here ▸ low
    · cases e
  · cases e

theorem lower_holds (sane : P.sane = true) (h : l.Placed P σ s) {L : Lowered}
    (ok : l.lower P = .ok L) : L.Holds σ s ∧
      Storage.Represents P.layout σ.asked (l.state.writes.over σ (σ.store 0))
        (P.cells (post σ L.writes s)) := by
  have wf : P.layout.WellFormed := by
    simp only [Package.sane,Bool.and_eq_true] at sane
    exact sane.1.1
  unfold Leaf.lower at ok
  simp only [bind,Except.bind,pure,Except.pure] at ok
  split at ok
  · contradiction
  next reads hr =>
  split at ok <;> cases ok
  next rows hw =>
  refine ⟨⟨fun r m => ?_,fun e m => ?_,fun t m => words_small wf h m⟩,rows_stand sane h hw⟩
  · simp only [List.mem_filterMap,id_eq,exists_eq_right] at m
    obtain ⟨t,_,ht⟩ := mapM_mem hr m
    unfold Leaf.read at ht
    split at ht
    · split at ht <;> cases ht
      next e => exact read_den h e
    · cases ht
  · obtain ⟨t,_,ht⟩ := List.mem_filterMap.mp m
    exact compare_den sane h ht

/-! ### Conditions of one method -/

/-- The call as the specification sees it. -/
def called (m : Spec.Method) (σ : Val) : List Nat :=
  Abi.values (Spec.flat m.inputs) (Abi.head σ.frame.data (Abi.words m.inputs))

/-- The least calldata of a method that has a selector. -/
def least (m : Spec.Method) : Nat := 4+32*Abi.words m.inputs

def tooShort (n : Nat) (σ : Val) : Prop := σ.frame.data.length < n

instance (n : Nat) (σ : Val) : Decidable (tooShort n σ) :=
  inferInstanceAs (Decidable (_ < _))

/-- What is known about the answers on a path of this method. Shorter calldata fails before any call. -/
def Leaf.Heeds (P : Package) (m : Spec.Method) (low : Nat) (l : Leaf) (σ : Val) (s : Spec.State) : Prop :=
  ¬ tooShort low σ → Kept P.says (m.flow P.spec false s (ctx σ.base σ.frame) (called m σ)) (l.heard σ)

/-- The condition of one leaf of one method that needs `low` bytes of calldata. -/
def Leaf.Asks (P : Package) (m : Spec.Method) (low : Nat) (l : Leaf) (rows : List Row) (σ : Val)
    (s : Spec.State) : Prop :=
  let flow := m.flow P.spec false s (ctx σ.base σ.frame) (called m σ)
  match l.kind with
  | .fault => ¬ tooShort low σ ∧ σ.frame.readOnly = true ∧ m.view = false
  | .reverted => (tooShort low σ ∧ l.data.den σ = []) ∨
      (¬ tooShort low σ ∧ ∃ why n g, Follows flow ((l.heard σ).take n) g ∧ g.Fails why ∧
        l.data.den σ = Abi.failure P.spec why)
  | .returned => ¬ tooShort low σ ∧ ∃ r, Follows flow (l.heard σ) (.done r) ∧
      l.data.den σ = Abi.encode m.outputs r.values ∧
      logged σ l.calls ++ l.state.logs.reverse.map (SLog.den σ) = r.logs.map (Abi.log P.spec σ.frame.owner.val) ∧
      r.state = post σ rows s

omit H in
private theorem find_unique {ms : List Spec.Method} {α : Type} [DecidableEq α] (key : Spec.Method → α)
    (nd : (ms.map key).Nodup) {m : Spec.Method} (mem : m ∈ ms) (q : Spec.Method → Bool)
    (hq : ∀ x, q x = true ↔ key x = key m) : ms.find? q = some m := by
  induction ms with
  | nil => cases mem
  | cons x xs ih =>
    simp only [List.map_cons,List.nodup_cons,List.mem_map,not_exists,not_and] at nd
    rcases List.mem_cons.mp mem with rfl | mem
    · rw [List.find?_cons_of_pos ((hq _).mpr rfl)]
    · rw [List.find?_cons_of_neg (fun h => nd.1 m mem ((hq x).mp h).symm)]
      exact ih nd.2 mem

theorem method_input (sane : P.sane = true) {m : Spec.Method} (mem : m ∈ P.spec.methods)
    (sel : (Fact.test (isSelector (methodID m.canonical)) true).holds σ)
    (big : (Fact.test brief false).holds σ) :
    (Abi.input P.spec σ.frame.data =
      if tooShort (least m) σ then .invalid else .method m.canonical (called m σ)) ∧
    P.spec.methods.find? (·.canonical == m.canonical) = some m := by
  simp only [Package.sane,Abi.static,Bool.and_eq_true,decide_eq_true_eq] at sane
  have sel := of_decide_eq_true ((selector_test (methodID_lt _) true).mp sel)
  have big := of_decide_eq_false ((brief_test false).mp big)
  have find := find_unique (fun m => methodID m.canonical) sane.2.1.2 mem
    (fun x => decide (methodID x.canonical = read 4 σ.frame.data)) (by simp [sel])
  refine ⟨?_,find_unique (·.canonical) sane.2.2 mem _ (by simp)⟩
  unfold Abi.input Abi.target
  rw [ite_eq_right (by intro e; rw [e] at big; exact big (by decide)),ite_eq_right big,find]
  rfl

omit H in
theorem Leaf.fine_method (sane : P.sane = true) {m : Spec.Method} (mem : m ∈ P.spec.methods)
    {L : Lowered} (ok : l.lower P = .ok L)
    (route : ∀ x ∈ (Way.method m).route P.spec, x ∈ l.state.path)
    (vc : ∀ [Hash] (σ : Val) (s : Spec.State), σ.WF → Spec.Valid P.spec s → l.state.holds σ →
      L.Holds σ s → P.Free σ s → l.Heeds P m (least m) σ s → l.Asks P m (least m) L.writes σ s) : l.Fine P := by
  intro H σ s h free told
  have ⟨eqs,stand⟩ := lower_holds sane h.toPlaced ok
  have ⟨inp,find⟩ := method_input sane mem (h.path _ (route _ List.mem_cons_self))
    (h.path _ (route _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  have ask := vc σ s h.wf h.valid h.path eqs free fun long => by
    unfold Leaf.Told at told
    rw [inp,ite_eq_right long] at told
    simpa only [Spec.enter,find] using told
  unfold Leaf.Asks at ask
  unfold Leaf.Obeys
  dsimp only at ask ⊢
  rw [inp]
  cases k : l.kind <;> rw [k] at ask <;> dsimp only at ask ⊢
  · obtain ⟨long,r,flow,data,logs,state⟩ := ask
    rw [ite_eq_right long]
    refine ⟨r,?_,?_,logs,by rw [state]; exact stand⟩
    · simp only [Spec.enter,find]; exact flow
    · simp only [Abi.outputs,find,Option.map_some,Option.getD_some]; exact data
  · rcases ask with ⟨short,data⟩ | ⟨long,why,n,g,flow,fails,data⟩
    · rw [ite_eq_left short]
      exact ⟨.empty,0,_,.nil _,.now,data⟩
    · rw [ite_eq_right long]
      exact ⟨why,n,g,by simp only [Spec.enter,find]; exact flow,fails,data⟩
  · obtain ⟨long,ro,view⟩ := ask
    rw [ite_eq_right long]
    exact ⟨ro,by simp only [writes,find,Option.any_some,view]; rfl⟩

omit H in
/-- Empty calldata selects `receive`. -/
theorem Leaf.fine_receive (sane : P.sane = true) {m : Spec.Method} (mem : P.spec.receive = some m)
    (inputs : m.inputs = []) (outputs : m.outputs = []) {L : Lowered} (ok : l.lower P = .ok L)
    (route : ∀ x ∈ (Way.receive m).route P.spec, x ∈ l.state.path)
    (vc : ∀ [Hash] (σ : Val) (s : Spec.State), σ.WF → Spec.Valid P.spec s → l.state.holds σ →
      L.Holds σ s → P.Free σ s → l.Heeds P m 0 σ s → l.Asks P m 0 L.writes σ s) : l.Fine P := by
  intro H σ s h free told
  have ⟨eqs,stand⟩ := lower_holds sane h.toPlaced ok
  have none_ := of_decide_eq_true ((empty_test true).mp (h.path _ (route _ List.mem_cons_self)))
  have inp : Abi.input P.spec σ.frame.data = .plain := by unfold Abi.input; rw [ite_eq_left none_]
  have long : ¬ tooShort 0 σ := Nat.not_lt_zero _
  have args : called m σ = [] := by unfold called; rw [inputs]; unfold Abi.values; rfl
  have enter : P.spec.enter s (ctx σ.base σ.frame) .plain = m.flow P.spec false s (ctx σ.base σ.frame) [] := by
    simp only [Spec.enter,mem]
  have ask := vc σ s h.wf h.valid h.path eqs free fun _ => by
    unfold Leaf.Told at told
    rwa [inp,enter,← args] at told
  unfold Leaf.Asks at ask
  unfold Leaf.Obeys
  dsimp only at ask ⊢
  rw [args] at ask
  rw [inp]
  rw [enter]
  cases k : l.kind <;> rw [k] at ask <;> dsimp only at ask ⊢
  · obtain ⟨_,r,flow,data,logs,state⟩ := ask
    exact ⟨r,flow,by rw [data,outputs]; rfl,logs,by rw [state]; exact stand⟩
  · rcases ask with ⟨short,_⟩ | ⟨_,ask⟩
    · exact absurd short long
    · exact ask
  · obtain ⟨_,ro,_⟩ := ask
    exact ⟨ro,by simp only [writes,mem,Option.isSome_some]⟩

omit H in
/-- No method was selected, so the call must fail silently. -/
theorem Leaf.fine_other {w : Way}
    (way : w.route P.spec = Way.unknown.route P.spec ∨ w.route P.spec = Way.brief.route P.spec)
    (route : ∀ x ∈ w.route P.spec, x ∈ l.state.path)
    (vc : l.kind = .reverted ∧ l.data = []) : l.Fine P := by
  intro H σ s h _ _
  obtain ⟨kind,data⟩ := vc
  · have fails : P.spec.enter s (ctx σ.base σ.frame) (Abi.input P.spec σ.frame.data) = .fail .empty := by
      unfold Abi.input
      have facts : ∀ x ∈ w.route P.spec, x.holds σ := fun x m => h.path x (route x m)
      split
      · next empty_ =>
        have : P.spec.receive = none := by
          cases some_ : P.spec.receive with
          | none => rfl
          | some m =>
            have mem : Fact.test empty false ∈ filled P.spec := by
              unfold filled; rw [some_]; exact List.mem_singleton_self _
            have : (Fact.test empty false).holds σ := by
              rcases way with e | e <;> refine facts _ (e ▸ ?_)
              · exact List.mem_append_right _ mem
              · exact List.mem_cons_of_mem _ mem
            exact absurd empty_ (of_decide_eq_false ((empty_test false).mp this))
        simp only [Spec.enter,this]
      rcases way with e | e
      · rw [e] at facts
        have : Abi.target P.spec σ.frame.data = Option.none := by
          unfold Abi.target
          split
          · rfl
          refine List.find?_eq_none.mpr fun m mem => ?_
          have := facts (.test (isSelector (methodID m.canonical)) false)
            (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_map_of_mem (f := fun m => Fact.test
              (isSelector (methodID (Spec.Method.canonical m))) false) mem)))
          have := of_decide_eq_false ((selector_test (methodID_lt _) false).mp this)
          simpa using this
        rw [this]; rfl
      · have := h.path _ (route (.test brief true) (e ▸ List.mem_cons_self))
        have := of_decide_eq_true ((brief_test true).mp this)
        have : Abi.target P.spec σ.frame.data = Option.none := by
          unfold Abi.target; rw [ite_eq_left this]
        rw [this]; rfl
    unfold Leaf.Obeys
    dsimp only
    rw [kind,data]
    exact ⟨.empty,0,_,.nil _,by rw [fails]; exact .now,rfl⟩

omit H in
theorem Leaf.proved_void (void : l.Void) : l.Proved P := by
  unfold Leaf.Proved
  split
  · exact fun σ _ h _ => (void σ h.wf h.path).elim
  · exact fun σ _ h _ => (void σ h.wf h.path).elim

omit H in
theorem Leaf.owes_of (sane : P.sane = true) {L : Lowered} (ok : l.lower P = .ok L) {g : Owed}
    (vc : ∀ [Hash] (σ : Val) (s : Spec.State), σ.WF → Spec.Valid P.spec s → l.state.holds σ →
      L.Holds σ s → P.Free σ s → g.holds σ) : l.Owes P g :=
  fun σ s h free => vc σ s h.wf h.valid h.path (lower_holds sane h.toPlaced ok).1 free

end Exec
end Hence.Core
