import Hence.Core.Spec.Leaves
import Hence.Core.Theory.Balances

/-!
What a contract can ask others for, read from its source. `Body.requests` goes through every step of every branch, and each kind of step
has its own case: a new one does not compile until somebody has decided what it asks for.
-/
namespace Hence.Core.Spec

/-- The calls in a body: the line, the target, what is called, and who can come in meanwhile. -/
structure Ask where
  line : Nat
  target : Expr
  sig : Signature
  during : List String

def Step.requests (line : Nat) : Step → List Ask
  | .bind _ => [] | .choose .. => [] | .require .. => [] | .write .. => [] | .emit .. => []
  | .call target sig _ _ _ during => [⟨line,target,sig,during⟩]
  | .send .. => [] | .create .. => []

def Body.requests : Body → List Ask
  | .stop => [] | .ret _ => []
  | .step line _ s rest => s.requests line ++ rest.requests
  | .branch _ _ yes no rest => yes.requests ++ no.requests ++ rest.requests
  | .inline _ _ _ _ body rest => body.requests ++ rest.requests

/-- Pays ether without calling a method. -/
def Step.pays : Step → Bool
  | .bind _ => false | .choose .. => false | .require .. => false | .write .. => false | .emit .. => false
  | .call .. => false | .send .. => true | .create .. => false

def Body.pays : Body → Bool
  | .stop => false | .ret _ => false
  | .step _ _ s rest => s.pays || rest.pays
  | .branch _ _ yes no rest => yes.pays || no.pays || rest.pays
  | .inline _ _ _ _ body rest => body.pays || rest.pays

/-- Every request on the way has this property. -/
def Flow.Every (Q : Request → Prop) : Flow → Prop
  | .done _ | .fail _ | .stuck => True
  | .call q _ k => Q q ∧ ∀ s r, (k s r).Every Q

theorem Flow.Every.goes {Q : Request → Prop} : ∀ {f : Flow} {xs : List Act} {o : Outcome}, f.Every Q → f.Goes xs o → ∀ x ∈ xs, Q x.request
  | .done _, [], _, _, _ => nofun
  | .call q w k, x :: xs, o, e, g => by
    intro y m
    rcases List.mem_cons.mp m with rfl | m
    · exact g.1.1 ▸ e.1
    · exact (e.2 _ _).goes g.2 y m
  | .done _, _ :: _, _, _, g | .fail _, _, _, _, g | .stuck, _, _, _, g => by simp [Flow.Goes] at g
  | .call .., [], _, _, g => by simp [Flow.Goes] at g

/-- A request comes from one of these calls. Where the source names a field as its target, or an entry of a table by constant keys, it is
    the value there in a state of which `K` is known. -/
def Request.From (K : State → Prop) (as : List Ask) (pays : Bool) : Request → Prop
  | .call to _ sig _ _ => ∃ a ∈ as, a.sig = sig ∧ ∃ s, K s ∧ ∀ g ks, a.target = .read g (ks.map .lit) → to = s g ks
  | .send .. => pays = true
  | .create .. => True

variable {p : Core.Spec} {first : Bool} {c : Ctx} {Q : Request → Prop} {K : State → Prop}

theorem evalAll_lits {s : State} {c : Ctx} {env : List Nat} : ∀ ks : List Nat, evalAll s c env (ks.map .lit) = some ks
  | [] => rfl
  | k :: ks => by simp [evalAll,Expr.eval,evalAll_lits ks]

private theorem step_every {st : Step} {line : Nat} (all : ∀ q : Request, q.From K (st.requests line) st.pays → Q q) {next : Frame → Flow} (wins : (∀ a ∈ st.requests line, a.during = []) ∨ ∀ s, K s)
    (go : ∀ g : Frame, K g.state → (next g).Every Q) :
    ∀ f : Frame, K f.state → (st.run p first c f next).Every Q := by
  intro f here
  cases st with
  | bind e => dsimp only [Step.run]; split; · exact go _ here
              · trivial
  | choose k test =>
    dsimp only [Step.run]; split
    · exact go _ here
    · split <;> trivial
  | require test why => dsimp only [Step.run]; split; · trivial
                        · trivial
                        · exact go _ here
  | write table keys change => dsimp only [Step.run]; split; · exact go _ here
                               · trivial
  | emit event es =>
    dsimp only [Step.run]; split
    · split
      · exact go _ here
      · trivial
    · trivial
  | call target sig es value trust during =>
    dsimp only [Step.run]; split
    next to _ _ tos _ _ =>
      have there : ∀ g ks, target = .read g (ks.map .lit) → to = f.state g ks := fun g ks e => by
        subst e; simpa [Frame.eval,Expr.eval,evalAll_lits] using tos.symm
      split
      · trivial
      · split
        · refine ⟨all _ ⟨_,List.mem_singleton.mpr rfl,rfl,f.state,here,there⟩,fun t r => ?_⟩
          cases r with
          | failed => trivial
          | returned rs => dsimp only; split; · exact go _ here
                           · trivial
        next shut =>
          split
          · refine ⟨all _ ⟨_,List.mem_singleton.mpr rfl,rfl,f.state,here,there⟩,fun t r => ?_⟩
            cases r with
            | failed => trivial
            | returned rs => dsimp only; split; · exact go _ (wins.elim (fun no => absurd (no _ (List.mem_singleton.mpr rfl)) shut) fun k => k _)
                             · trivial
          · trivial
          · trivial
    · trivial
  | send target value =>
    dsimp only [Step.run]; split
    · split
      · trivial
      · refine ⟨all _ (show Step.pays _ = true from rfl),fun t r => ?_⟩
        cases r with
        | failed => trivial
        | returned _ => exact go _ here
    · trivial
  | create name inputs es value =>
    dsimp only [Step.run]; split
    · split
      · trivial
      · refine ⟨all _ trivial,fun t r => ?_⟩
        dsimp only
        split
        · split
          · exact go _ here
          · trivial
        · trivial
    · trivial

theorem Request.From.mono {as bs : List Ask} {m n : Bool} (sub : ∀ a ∈ as, a ∈ bs) (pays : m = true → n = true) : ∀ {q : Request}, q.From K as m → q.From K bs n
  | .call .., ⟨a,m,e⟩ => ⟨a,sub a m,e⟩
  | .send .., h => pays h
  | .create .., h => h

private theorem body_every (b : Body) (all : ∀ q : Request, q.From K b.requests b.pays → Q q) (wins : (∀ a ∈ b.requests, a.during = []) ∨ ∀ s, K s) :
    ∀ {back : List Nat → Frame → Flow} {next : Frame → Flow}, (∀ vs (g : Frame), K g.state → (back vs g).Every Q) → (∀ g : Frame, K g.state → (next g).Every Q) →
      ∀ f : Frame, K f.state → (b.run p first c f back next).Every Q := by
  induction b with
  | stop => exact fun _ go => go
  | ret es =>
    intro back next ret _ f here
    dsimp only [Body.run]; split
    · exact ret _ f here
    · trivial
  | step line names st rest ih =>
    intro back next ret go
    exact step_every (line := line) (fun q h => all q (h.mono (fun _ m => List.mem_append_left _ m) (by simp +contextual [Body.pays]))) (wins.imp_left fun k a m => k a (List.mem_append_left _ m))
      (ih (fun q h => all q (h.mono (fun _ m => List.mem_append_right _ m) (by simp +contextual [Body.pays]))) (wins.imp_left fun k a m => k a (List.mem_append_right _ m)) ret go)
  | branch line test yes no rest iy in_ ir =>
    intro back next ret go f here
    have join : ∀ g : Frame, K g.state → (rest.run p first c {g with env := f.env} back next).Every Q :=
      fun g k => ir (fun q h => all q (h.mono (fun _ m => List.mem_append_right _ m) (by simp +contextual [Body.pays]))) (wins.imp_left fun k a m => k a (List.mem_append_right _ m)) ret go _ k
    dsimp only [Body.run]; split
    · trivial
    · exact in_ (fun q h => all q (h.mono (fun _ m => List.mem_append_left _ (List.mem_append_right _ m)) (by simp +contextual [Body.pays]))) (wins.imp_left fun k a m => k a (List.mem_append_left _ (List.mem_append_right _ m))) ret join f here
    · exact iy (fun q h => all q (h.mono (fun _ m => List.mem_append_left _ (List.mem_append_left _ m)) (by simp +contextual [Body.pays]))) (wins.imp_left fun k a m => k a (List.mem_append_left _ (List.mem_append_left _ m))) ret join f here
  | inline line name names args body rest ib ir =>
    intro back next ret go f here
    have after (vs : List Nat) : ∀ g : Frame, K g.state → (rest.run p first c {g with env := f.env ++ vs} back next).Every Q :=
      fun g k => ir (fun q h => all q (h.mono (fun _ m => List.mem_append_right _ m) (by simp +contextual [Body.pays]))) (wins.imp_left fun k a m => k a (List.mem_append_right _ m)) ret go _ k
    dsimp only [Body.run]; split
    · trivial
    · exact ib (fun q h => all q (h.mono (fun _ m => List.mem_append_left _ m) (by simp +contextual [Body.pays]))) (wins.imp_left fun k a m => k a (List.mem_append_left _ m)) after (after []) _ here

private theorem finish_every (outs : List Slot) (vs : List Nat) (f : Frame) : (finish p first outs vs f).Every Q := by
  unfold finish; split
  · trivial
  · split <;> trivial

theorem Method.every {m : Method} (all : ∀ q : Request, q.From K m.body.requests m.body.pays → Q q) (wins : (∀ a ∈ m.body.requests, a.during = []) ∨ ∀ s, K s)
    (s : State) (here : K s) (args : List Nat) : (m.flow p first s c args).Every Q := by
  unfold Method.flow; split
  · trivial
  · split
    · trivial
    · exact body_every m.body all wins (fun vs f _ => finish_every m.outputs vs f) (fun f _ => finish_every m.outputs [] f) _ here

/-- All calls of a contract to others. The constructor makes none. -/
def asks (p : Core.Spec) : List Ask := (p.methods ++ p.receive.toList).flatMap (·.body.requests)
def pays (p : Core.Spec) : Bool := (p.methods ++ p.receive.toList).any (·.body.pays)

/-- **Every request of a contract comes from a call in its source.** -/
theorem enter_from {s : State} {i : Input} {xs : List Act} {o : Outcome} (wins : (∀ a ∈ asks p, a.during = []) ∨ ∀ s, K s) (here : K s)
    (h : (p.enter s c i).Goes xs o) : ∀ x ∈ xs, x.request.From K (asks p) (pays p) := by
  refine Flow.Every.goes ?_ h
  have each {m : Method} (mem : m ∈ p.methods ++ p.receive.toList) (args : List Nat) : (m.flow p false s c args).Every (Request.From K (asks p) (pays p)) :=
    Method.every (fun q h => h.mono (fun a k => List.mem_flatMap.mpr ⟨m,mem,k⟩) fun k => List.any_eq_true.mpr ⟨m,mem,k⟩)
      (wins.imp_left fun k a n => k a (List.mem_flatMap.mpr ⟨m,mem,n⟩)) s here args
  unfold Spec.enter; split
  · trivial
  · split
    · next e => exact each (by simp [e]) _
    · trivial
  · split
    · next e => exact each (List.mem_append_left _ (List.mem_of_find?_eq_some e)) _
    · trivial

theorem Body.shut_asks : ∀ {b : Body}, b.shut = true → ∀ a ∈ b.requests, a.during = []
  | .stop, _, _, m | .ret _, _, _, m => by simp [Body.requests] at m
  | .step line _ s rest, h, a, m => by
    simp only [Body.shut,Bool.and_eq_true] at h
    rcases List.mem_append.mp m with m | m
    · cases s with
      | call => cases List.mem_singleton.mp m; exact List.isEmpty_iff.mp h.1
      | _ => cases m
    · exact Body.shut_asks h.2 a m
  | .branch _ _ yes no rest, h, a, m => by
    simp only [Body.shut,Bool.and_eq_true] at h
    simp only [Body.requests,List.mem_append] at m
    rcases m with (m | m) | m
    · exact Body.shut_asks h.1.1 a m
    · exact Body.shut_asks h.1.2 a m
    · exact Body.shut_asks h.2 a m
  | .inline _ _ _ _ body rest, h, a, m => by
    simp only [Body.shut,Bool.and_eq_true] at h
    rcases List.mem_append.mp m with m | m
    · exact Body.shut_asks h.1 a m
    · exact Body.shut_asks h.2 a m

theorem shut_asks [alone : OneCallAtATime p] : ∀ a ∈ asks p, a.during = [] := by
  intro a m
  obtain ⟨b,k,m⟩ := List.mem_flatMap.mp m
  exact Body.shut_asks (List.all_eq_true.mp alone.shut b (List.mem_append.mpr ((List.mem_append.mp k).imp_left (List.mem_cons_of_mem _)))) a m

end Hence.Core.Spec

/-! ### What `gain` counts -/
namespace Hence.Core.Spec

/-- `gain` sees everything that a call of this method can move: it is a view, or a transfer of an amount as the standard declares it. This is
    a list of what is allowed. Whatever is not on it, such as `mint`, `approve` or a method that nobody has heard of, is not counted.
    `Request.conserved` shows that nothing on it is missed. So a view with the name of a transfer is not on it, since it moves nothing, and
    neither is a transfer of anything but one `uint256`. -/
def Signature.counted (sig : Signature) : Bool :=
  let shape := sig.inputs.map fun s => (s.wire,s.count)
  sig.plain == sig.name && if sig.name == "transfer" then !sig.view && shape == [(.address,none),(.uint 256,none)]
    -- without a result it can be a token whose third argument is a name and no amount
    else if sig.name == "transferFrom" then !sig.view && shape == [(.address,none),(.address,none),(.uint 256,none)] && !sig.outputs.isEmpty
    else sig.view

/-- The calls in the source that `gain` does not count. For each of them the report has a condition: it does not go to the token. -/
def uncounted (p : Core.Spec) : List Ask := (asks p).filter (!·.sig.counted)

def Request.Counted : Request → Prop
  | .call _ _ sig _ _ => sig.counted = true
  | .send .. | .create .. => True

/-- All methods that the contract calls, `receive` if it pays ether without calling one. A law about the token has to know the counted ones. -/
def countsAll (p : Core.Spec) (used : List String) : Bool :=
  (!pays p || used.contains "receive") && (asks p).all fun a => !a.sig.counted || used.contains a.sig.name

/-- Why `gain` can miss something at the token in the field `token`. Each one is a condition in the report. -/
inductive Gap where
  /-- A call that is not on the list. `at_` is the field with its target, if the source names one. -/
  | call (method : String) (at_ : Option String)
  /-- The field gets another token here, and `gain` looks at one of them only. -/
  | changes
  /-- The contract can call itself here, and this call counts as one of the others. -/
  | itself (method : String)
  /-- The contract offers this method of a token itself, so it can be the token in its own field. -/
  | offers (method : String)
  deriving Repr, DecidableEq

structure Gap.Place where
  within : String
  line : Nat
  gap : Gap
  deriving Repr, DecidableEq

/-- The expression reads this field, or this entry of a table. -/
def Expr.standsAt (e : Expr) (x : String × List Nat) : Bool := e.same (.read x.1 (x.2.map .lit))

def constantKeys : List Expr → Option (List Nat)
  | [] => some []
  | .lit n :: es => (constantKeys es).map (n :: ·)
  | _ => none

/-- The field that an expression reads, with its keys if they are constants. -/
def Expr.entry : Expr → Option (String × List Nat)
  | .read f es => (constantKeys es).map (f,·)
  | _ => none

/-- The condition says that these two entries differ. A field is an entry without keys. -/
def Expr.differs (f g : String × List Nat) : Expr → Bool
  | .ite (.op .eq a b) (.lit 0) (.lit 1) => a.standsAt f && b.standsAt g || a.standsAt g && b.standsAt f
  -- both of two conditions
  | .ite x y (.lit 0) => x.differs f g || y.differs f g
  | _ => false

/-- Two entries that hold different tokens in the whole history: an invariant says so, and only the constructor sets them. Otherwise a
    token that is in one of them now could have been in the other one before. -/
def entriesDiffer (p : Core.Spec) (f g : String × List Nat) : Bool :=
  (p.invariants.any fun i => match i.rule with | .holds e => e.differs f g | _ => false) &&
    (p.methods ++ p.receive.toList).all fun m => m.body.spares f.1 && m.body.spares g.1

/-- All keys of a table over enumerations. For other keys there is no such list, and the empty one stands for that. -/
def everyKey : List Ty → List (List Nat)
  | [] => [[]]
  | .index n :: ts => (List.range n).flatMap fun k => (everyKey ts).map (k :: ·)
  | _ => []

/-- The target of a call never is the token, whichever of the entries `ats` of the field `token` it stands in. The proof needs the keys of
    the target, so they have to be constants. -/
def farFrom (p : Core.Spec) (token : String) (ats : List (List Nat)) (target : Expr) : Bool :=
  match target.entry with
  | some g => !ats.isEmpty && ats.all fun ks => entriesDiffer p (token,ks) g
  | none => false

/-- What one step can hide. `far` says of a target that it never is the token. -/
def Step.gaps (token : String) (far : Expr → Bool) : Step → List Gap
  | .bind _ => [] | .choose .. => [] | .require .. => [] | .emit .. => []
  | .write table _ _ => if table == token then [.changes] else []
  | .call target sig _ _ _ during =>
    let field := match target with | .read f _ => some f | _ => none
    (if sig.counted || far target then [] else [.call sig.name field]) ++
      if during.contains sig.name then [.itself sig.name] else []
  -- Ether is another token.
  | .send .. => [] | .create .. => []

def Body.gaps (token : String) (far : Expr → Bool) : Body → List (Nat × Gap)
  | .stop => [] | .ret _ => []
  | .step line _ s rest => (s.gaps token far).map (line,·) ++ rest.gaps token far
  | .branch _ _ yes no rest => yes.gaps token far ++ no.gaps token far ++ rest.gaps token far
  | .inline _ _ _ _ body rest => body.gaps token far ++ rest.gaps token far

/-- The transfers of a token. -/
def transfers : List String := ["transfer(address,uint256)","transferFrom(address,address,uint256)"]

/-- The transfers that the contract offers. What people move there is no request, so `gain` does not count it. -/
def offered (p : Core.Spec) : List Gap.Place := (p.methods.filter fun m => transfers.contains m.canonical).map fun m => ⟨m.name,m.line,.offers m.name⟩

/-- **All that `gain` can miss at the token in this field.** The report has a condition for each place, and none means that nothing is missed.
    A contract that offers transfers can be the token in its own field, even if it never calls it: then everybody gains by a direct
    `transfer`, and `gain` is 0. Without a field, `""`, nothing says that the contract knows the token, and this does not count.
    If the field is a table, `ats` are the keys that the statement can mean. -/
def gaps (p : Core.Spec) (token : String) (ats : List (List Nat) := [[]]) : List Gap.Place :=
  (if token.isEmpty then [] else offered p) ++
  ((p.methods ++ p.receive.toList).flatMap fun m => (m.body.gaps token (farFrom p token ats)).map fun (n,g) => ⟨m.name,n,g⟩).eraseDups

/-- A call at a field that never holds the token. -/
def Ask.elsewhere (far : Expr → Bool) (a : Ask) : Bool := far a.target

theorem Body.gaps_asks {token : String} {far : Expr → Bool} : ∀ {b : Body}, b.gaps token far = [] → ∀ a ∈ b.requests, a.sig.counted || a.elsewhere far
  | .stop, _, _, m | .ret _, _, _, m => by simp [Body.requests] at m
  | .step line _ s rest, h, a, m => by
    simp only [Body.gaps,List.append_eq_nil_iff,List.map_eq_nil_iff] at h
    rcases List.mem_append.mp m with m | m
    · cases s with
      | call target sig es value trust during =>
        cases List.mem_singleton.mp m
        have := (List.append_eq_nil_iff.mp h.1).1
        by_cases k : (sig.counted || (Ask.elsewhere far ⟨line,target,sig,during⟩)) = true
        · exact k
        · exact absurd this (by simp only [Ask.elsewhere] at k; rw [ite_eq_right k]; exact List.cons_ne_nil _ _)
      | _ => cases m
    · exact Body.gaps_asks h.2 a m
  | .branch _ _ yes no rest, h, a, m => by
    simp only [Body.gaps,List.append_eq_nil_iff] at h
    simp only [Body.requests,List.mem_append] at m
    rcases m with (m | m) | m
    · exact Body.gaps_asks h.1.1 a m
    · exact Body.gaps_asks h.1.2 a m
    · exact Body.gaps_asks h.2 a m
  | .inline _ _ _ _ body rest, h, a, m => by
    simp only [Body.gaps,List.append_eq_nil_iff] at h
    rcases List.mem_append.mp m with m | m
    · exact Body.gaps_asks h.1 a m
    · exact Body.gaps_asks h.2 a m

/-- Where the report has no condition, `gain` counts every call in the source that can go to the token. -/
theorem uncounted_of_gaps {p : Core.Spec} {token : String} {ats : List (List Nat)} (none_ : gaps p token ats = []) : ∀ a ∈ uncounted p, a.elsewhere (farFrom p token ats) = true := by
  intro a m
  obtain ⟨m,no⟩ := List.mem_filter.mp m
  obtain ⟨b,k,m⟩ := List.mem_flatMap.mp m
  have empty : b.body.gaps token (farFrom p token ats) = [] := by
    refine List.eq_nil_iff_forall_not_mem.mpr fun ⟨n,g⟩ mem => ?_
    have : (⟨b.name,n,g⟩ : Gap.Place) ∈ gaps p token ats :=
      List.mem_append_right _ <| List.mem_eraseDups.mpr (List.mem_flatMap.mpr ⟨b,k,List.mem_map.mpr ⟨_,mem,rfl⟩⟩)
    rw [none_] at this; cases this
  have := Body.gaps_asks empty a m
  simp_all

theorem constantKeys_eq : ∀ {es : List Expr} {ks : List Nat}, constantKeys es = some ks → es = ks.map .lit
  | [], _, h => by cases h; rfl
  | e :: es, ks, h => by
    unfold constantKeys at h
    split at h
    · next => simp_all
    · next n rest e' =>
      cases e'
      cases k : constantKeys es with
      | none => simp [k] at h
      | some js => simp [k] at h; subst h; rw [constantKeys_eq k]; rfl
    · cases h

theorem Expr.entry_eq {e : Expr} {g : String × List Nat} (h : e.entry = some g) : e = .read g.1 (g.2.map .lit) := by
  unfold Expr.entry at h
  split at h
  · next f es =>
    cases k : constantKeys es with
    | none => simp [k] at h
    | some js => simp [k] at h; subst h; rw [constantKeys_eq k]
  · cases h

theorem Expr.standsAt_eval {e : Expr} {x : String × List Nat} {s : State} (h : e.standsAt x = true) : e.eval s nobody [] = some (s x.1 x.2) := by
  rw [(Expr.same_iff _ _).mp h]; simp [Expr.eval,evalAll_lits]

theorem Expr.differs_sound {f g : String × List Nat} {s : State} {e : Expr} {n : Nat} :
    e.differs f g = true → e.eval s nobody [] = some n → n ≠ 0 → s f.1 f.2 ≠ s g.1 g.2 := by
  fun_induction Expr.differs f g e generalizing n with
  | case1 a b =>
    intro d t z same
    simp only [Bool.or_eq_true,Bool.and_eq_true] at d
    rcases d with ⟨x,y⟩ | ⟨x,y⟩ <;>
    · simp [Expr.eval,Expr.standsAt_eval x,Expr.standsAt_eval y,Op.apply,same] at t
      exact z t.symm
  | case2 x y ix iy =>
    intro d t z
    simp only [Expr.eval] at t
    cases k : x.eval s nobody [] with
    | none => simp [k] at t
    | some m =>
      by_cases o : m = 0
      · exact absurd (by simpa [k,o] using t.symm) z
      · have t : y.eval s nobody [] = some n := by simpa [k,o] using t
        rcases (Bool.or_eq_true _ _).mp d with d | d
        · exact ix d k o
        · exact iy d t z
  | case3 => exact nofun

/-- A request to the token that the list does not name is counted. -/
theorem counted_of_gaps [OneCallAtATime p] {token : String} {ats : List (List Nat)} (none_ : gaps p token ats = []) {s : State} {i : Input} {xs : List Act} {o : Outcome}
    (valid : Valid p s) (h : (p.enter s c i).Goes xs o) : ∀ ks ∈ ats, ∀ x ∈ xs, x.request.to = some (s token ks) → x.request.Counted := by
  intro ks here x m
  have from_ := enter_from (K := (· = s)) (.inl shut_asks) rfl h x m
  revert from_
  cases x.request with
  | create | send => exact fun _ _ => trivial
  | call to v sig args trust =>
    intro ⟨a,m,e,t,same,there⟩ at_
    subst e same
    cases at_
    show a.sig.counted = true
    cases k : a.sig.counted with
    | true => rfl
    | false =>
      have far := uncounted_of_gaps none_ a (List.mem_filter.mpr ⟨m,by simp only [k,Bool.not_false]⟩)
      unfold Ask.elsewhere farFrom at far
      split at far
      next g e =>
        simp only [Bool.and_eq_true,List.all_eq_true] at far
        have far := far.2 ks here
        simp only [entriesDiffer,Bool.and_eq_true,List.any_eq_true] at far
        obtain ⟨⟨r,mem,d⟩,_⟩ := far
        have holds := valid.2 r mem
        split at d
        next cond e' =>
          rw [e'] at holds
          exact absurd (there g.1 g.2 (Expr.entry_eq e)) (Expr.differs_sound d holds Nat.one_ne_zero)
        next => cases d
      next => cases far

theorem Body.gaps_spares {token : String} {far : Expr → Bool} : ∀ {b : Body}, b.gaps token far = [] → b.spares token = true
  | .stop, _ | .ret _, _ => rfl
  | .step line _ s rest, h => by
    simp only [Body.gaps,List.append_eq_nil_iff,List.map_eq_nil_iff] at h
    have := Body.gaps_spares h.2
    simp only [Body.spares,Body.writes,List.all_append,Bool.and_eq_true] at this ⊢
    refine ⟨?_,this⟩
    cases s <;> simp_all [Step.gaps,Step.writes]
  | .branch _ _ yes no rest, h => by
    simp only [Body.gaps,List.append_eq_nil_iff] at h
    have a := Body.gaps_spares h.1.1; have b := Body.gaps_spares h.1.2; have c := Body.gaps_spares h.2
    simp only [Body.spares,Body.writes,List.all_append,Bool.and_eq_true] at a b c ⊢
    exact ⟨⟨a,b⟩,c⟩
  | .inline _ _ _ _ body rest, h => by
    simp only [Body.gaps,List.append_eq_nil_iff] at h
    have a := Body.gaps_spares h.1; have b := Body.gaps_spares h.2
    simp only [Body.spares,Body.writes,List.all_append,Bool.and_eq_true] at a b ⊢
    exact ⟨a,b⟩

theorem gaps_body {token : String} {ats : List (List Nat)} (none_ : gaps p token ats = []) {b : Method} (k : b ∈ p.methods ++ p.receive.toList) : b.body.gaps token (farFrom p token ats) = [] := by
  refine List.eq_nil_iff_forall_not_mem.mpr fun ⟨n,g⟩ mem => ?_
  have : (⟨b.name,n,g⟩ : Gap.Place) ∈ gaps p token ats :=
    List.mem_append_right _ <| List.mem_eraseDups.mpr (List.mem_flatMap.mpr ⟨b,k,List.mem_map.mpr ⟨_,mem,rfl⟩⟩)
  rw [none_] at this; cases this

theorem leaves_goes {T : String} : ∀ {f : Flow} {s : State} {xs : List Act} {o : Outcome}, f.Shut → f.Leaves T s → f.Goes xs o → Same T s o.state
  | .done _, _, [], _, _, l, g => by cases g; exact l
  | .call q w k, s, x :: xs, o, sh, l, g => by
    obtain ⟨rfl,sh⟩ := sh
    exact leaves_goes (sh _ _) (l _ _) g.2
  | .done _, _, _ :: _, _, _, _, g | .fail _, _, _, _, _, _, g | .stuck, _, _, _, _, _, g => by simp [Flow.Goes] at g
  | .call .., _, [], _, _, _, g => by simp [Flow.Goes] at g

/-- The token stays the same if the list has nothing. -/
theorem token_stays [alone : OneCallAtATime p] {token : String} {ats : List (List Nat)} (none_ : gaps p token ats = []) {s : State} {i : Input} {xs : List Act} {o : Outcome}
    (h : (p.enter s c i).Goes xs o) (ks : List Nat) : o.state token ks = s token ks := by
  refine leaves_goes (enter_shut _ _) ?_ h ks
  have each {m : Method} (mem : m ∈ p.methods ++ p.receive.toList) (args : List Nat) : (m.flow p false s c args).Leaves token s :=
    Method.same (Body.gaps_spares (gaps_body none_ mem)) s args
  unfold Spec.enter; split
  · trivial
  · split
    · next e => exact each (by simp [e]) _
    · trivial
  · split
    · next e => exact each (List.mem_append_left _ (List.mem_of_find?_eq_some e)) _
    · trivial

namespace Together
variable {ι : Type} [DecidableEq ι] {p : ι → Core.Spec} [M : ∀ i, Model (p i)] [Family p]

/-- **What the conditions of the report say is enough.** If the calls that `gain` does not count do not go to the token, `gain` is what the
    contract has done to the balances of the group. -/
theorem gain_counts_where (h : Together p) {i j : ι} (ne : i ≠ j) {balance : (M j).State → Address → Nat} {used : List String}
    (law : Transfers (p j) balance used) (some_ : h.me j ≠ Spec.ether) (list : countsAll (p i) used = true)
    {J : State → Prop} (keeps : ∀ (s : State) (c : Call), c.Fits (p i) (h.me i) s → J s → J c.result.state) (start : J (h.life i).first.state)
    (rest : ∀ (s : State) (c : Call), J s → c.Fits (p i) (h.me i) s → ∀ x ∈ c.acts, x.request.to = some (h.me j) → x.request.Counted)
    (G : Group) :
    (h.life i).gain G (h.me j) =
      caused (fun s => (holding ((h.life i).outside G).eraseDups (balance ((M j).view s)) : Int)) (·.ctx.sender = h.me i) (h.life j).first.state (h.life j).calls := by
  have : OneCallAtATime (p i) := Family.shut i
  rw [Life.gain_alone,paidIn_token some_,Int.sub_zero,← gainAlone_once]
  refine h.turns.gain_from ne (fun _ _ => h.me_inj) h.mem_family law (nodup_eraseDups _) (fun m => (h.life i).not_member G (List.mem_eraseDups.mp m)) some_ keeps
    (fun s c valid fits x m to => ?_) nofun start ((h.life j).birth (M := M j)).1
  have from_ := enter_from (K := fun _ => True) (.inr fun _ => trivial) trivial fits.goes.goes x m
  have good := rest s c valid fits x m to
  simp only [countsAll,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',List.all_eq_true,List.contains_iff_mem] at list
  revert from_ to good
  cases x.request with
  | create => exact nofun
  | send a v => exact fun _ pay _ => ⟨list.1.resolve_left fun no => Bool.noConfusion (no.symm.trans pay),trivial⟩
  | call a v sig args trust =>
    intro _ ⟨a,m,e,_⟩ (ok : sig.counted = true)
    subst e
    have named := (list.2 a m).resolve_left fun no => Bool.noConfusion (no.symm.trans ok)
    simp only [Signature.counted,Bool.and_eq_true,beq_iff_eq] at ok
    exact ⟨show a.sig.plain ∈ used from ok.1 ▸ named,ok.1⟩

/-- **The list is right.** If `gain` counts all calls in the source of the contract, it is what the contract has done to the balances of the
    group. Nothing else about the contract has to be shown. -/
theorem gain_counts (h : Together p) {i j : ι} (ne : i ≠ j) {balance : (M j).State → Address → Nat} {used : List String} (law : Transfers (p j) balance used)
    (some_ : h.me j ≠ Spec.ether) (list : countsAll (p i) used = true) (none_ : uncounted (p i) = []) (G : Group) :
    (h.life i).gain G (h.me j) =
      caused (fun s => (holding ((h.life i).outside G).eraseDups (balance ((M j).view s)) : Int)) (·.ctx.sender = h.me i) (h.life j).first.state (h.life j).calls := by
  refine h.gain_counts_where ne law some_ list (J := fun _ => True) (fun _ _ _ _ => trivial) trivial (fun s c _ fits x m _ => ?_) G
  have from_ := enter_from (K := fun _ => True) (.inr fun _ => trivial) trivial fits.goes.goes x m
  revert from_
  cases x.request with
  | create | send => exact fun _ => trivial
  | call a v sig args trust =>
    intro ⟨a,m,e,_⟩
    subst e
    show a.sig.counted = true
    cases k : a.sig.counted with
    | true => rfl
    | false =>
      have there : a ∈ uncounted (p i) := List.mem_filter.mpr ⟨m,by simp only [k,Bool.not_false]⟩
      rw [none_] at there
      exact absurd there List.not_mem_nil

/-- **Where the report has no condition, nothing is missed.** `token` is the field with the token, `ks` its keys if it is
    a table, and it still holds this address.
    `ne` says that the contract is not its own token. This is exactly the condition `Gap.offers`, which the report has if the contract
    offers transfers. If it offers none, it cannot be such a token. -/
theorem gain_without_gaps (h : Together p) {i j : ι} (ne : i ≠ j) {balance : (M j).State → Address → Nat} {used : List String} (law : Transfers (p j) balance used)
    (some_ : h.me j ≠ Spec.ether) (list : countsAll (p i) used = true) {token : String} {ats : List (List Nat)}
    (none_ : gaps (p i) token ats = []) {ks : List Nat} (which : ks ∈ ats) (now : (h.life i).first.state token ks = h.me j) (G : Group) :
    (h.life i).gain G (h.me j) =
      caused (fun s => (holding ((h.life i).outside G).eraseDups (balance ((M j).view s)) : Int)) (·.ctx.sender = h.me i) (h.life j).first.state (h.life j).calls := by
  have : OneCallAtATime (p i) := Family.shut i
  exact h.gain_counts_where ne law some_ list (J := fun s => Valid (p i) s ∧ s token ks = h.me j)
    (fun s c fits here => ⟨(fits.step (M := M i) here.1).1,(token_stays none_ fits.goes.goes ks).trans here.2⟩) ⟨((h.life i).birth (M := M i)).1,now⟩
    (fun s c here fits x m to => counted_of_gaps none_ here.1 fits.goes.goes ks which x m (to.trans (congrArg some here.2.symm))) G

end Together
end Hence.Core.Spec
