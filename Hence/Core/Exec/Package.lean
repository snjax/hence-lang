import Hence.Core.Exec.Entry
import Hence.Core.Exec.Placed
import Hence.Core.Exec.Steady

/-! One symbolic run per selector, one for unknown selectors, one for calldata
without a selector and one for `receive` cover every input. Histories follow by induction. -/
namespace Hence.Core
open EVM World World.Execution

namespace Exec

def selectorWord : W := .bin .shr (.lit 224) (.word .data 0)
def brief : W := .bin .lt (.size .data) (.lit 4)
def isSelector (k : Nat) : W := .bin .eq (.lit k) selectorWord

def empty : W := .un .iszero (.size .data)

inductive Way where
  | brief
  | unknown
  | method (m : Spec.Method)
  | receive (m : Spec.Method)
  /-- A selector that no method has, for `receive any()`. -/
  | other (m : Spec.Method)

/-- Where empty calldata has a method of its own, the other runs leave it out. -/
def filled (p : Core.Spec) : Route := if p.receive.isSome then [.test Exec.empty false] else []

def Way.route (p : Core.Spec) : Way → Route
  | .brief => .test Exec.brief true :: filled p
  | .unknown | .other _ => .test Exec.brief false ::
      (p.methods.map fun m => .test (isSelector (methodID m.canonical)) false) ++ filled p
  | .method m => .test (isSelector (methodID m.canonical)) true :: .test Exec.brief false :: filled p
  | .receive _ => (if p.receiver.isSome then [] else [.test Exec.empty true]) ++ [.test Exec.brief true]

def ways (p : Core.Spec) : List Way := match p.receiver with
  | some m => .receive m :: .other m :: p.methods.map .method
  | none => .brief :: .unknown :: (p.methods.map .method ++ p.receive.toList.map .receive)

def Way.claim (P : Package) : Way → Nat
  | .method m => (P.gas.lookup m.canonical).getD 0
  | .receive _ | .other _ => P.bare
  | _ => P.idle

/-- The method that the selector names. -/
def Way.method? : Way → Option Spec.Method
  | .method m => some m
  | _ => none

/-- The method that an entry on this way runs, as the specification has it. -/
def Way.runs (p : Core.Spec) : Way → Option Spec.Method
  | .method m => p.methods.find? (·.canonical == m.canonical)
  | .receive _ | .other _ => p.receive
  | _ => none

/-- The calldata belongs to this way. -/
def Way.Meets (p : Core.Spec) (data : EVM.Bytes) (w : Way) : Prop :=
  Abi.target p data = w.method? ∧ (Abi.input p data = .plain → w.runs p = p.receive)

/-- The same as facts about the calldata, known before the first instruction. -/
def Way.given (N : Needs) : Way → Route
  | .method m => match N.lookup m.canonical with
    | some l => [.law l ((List.range (Abi.words m.inputs)).map fun i => .word .data (4+32*i))]
    | none => []
  | _ => []

/-- Everything that is known before the first instruction. -/
def Way.begin (P : Package) (N : Needs) (w : Way) : Route := w.given N ++ P.known ++ w.route P.spec

theorem given_nil (w : Way) : w.given [] = [] := by cases w <;> rfl

variable [H : Hash] {ρ : Val}

/-- The words behind the selector are the arguments. -/
theorem words_den (n : Nat) : ((List.range n).map fun i => W.word .data (4+32*i)).map (W.den ρ) =
    Abi.head ρ.frame.data n := by
  unfold Abi.head
  induction List.range n with
  | nil => rfl
  | cons i is ih => rw [List.map_cons,List.map_cons,List.map_cons,ih,W.den,Val.buf]

theorem Needs.given {N : Needs} {p : Core.Spec} (h : N.Hold p ρ.frame.data) {w : Way}
    (target : Abi.target p ρ.frame.data = w.method?) : ∀ x ∈ w.given N, x.holds ρ := by
  intro x m
  unfold Way.given at m
  split at m
  · next meth =>
    split at m
    · next l at_ =>
      have here := h meth l target at_
      rw [← words_den] at here
      rw [List.mem_singleton.mp m]
      exact here
    · cases m
  · cases m

theorem brief_test (b : Bool) :
    (Fact.test brief b).holds ρ ↔ (decide (ρ.frame.data.length < 4) = b) := by
  have e : Exec.brief.den ρ = flag (ρ.frame.data.length < 4) := flag_congr (by
    rw [show (W.lit 4).den ρ = 4 from Nat.mod_eq_of_lt (by decide)]; exact Iff.rfl)
  cases b <;> simp only [Fact.holds,e,ne_eq,flag_zero,decide_eq_true_eq,decide_eq_false_iff_not,
    Classical.not_not]

theorem empty_test (b : Bool) :
    (Fact.test empty b).holds ρ ↔ (decide (ρ.frame.data = []) = b) := by
  have e : Exec.empty.den ρ = flag (ρ.frame.data = []) := flag_congr List.length_eq_zero_iff
  cases b <;> simp only [Fact.holds,e,ne_eq,flag_zero,decide_eq_true_eq,decide_eq_false_iff_not,
    Classical.not_not]

theorem filled_holds {p : Core.Spec} (some_ : p.receive.isSome = true → ρ.frame.data ≠ []) :
    ∀ x ∈ filled p, x.holds ρ := by
  intro x m
  unfold filled at m
  split at m
  · next h => rw [List.mem_singleton.mp m]; exact (empty_test false).mpr (decide_eq_false (some_ h))
  · cases m

theorem selector_test {k : Nat} (small : k < 2^32) (b : Bool) :
    (Fact.test (isSelector k) b).holds ρ ↔ (decide (k = read 4 ρ.frame.data) = b) := by
  have e : (isSelector k).den ρ = flag (k = read 4 ρ.frame.data) := flag_congr (by
    have sel : selectorWord.den ρ = read 4 ρ.frame.data := by
      simp only [selectorWord,W.den,Bin.eval,Val.buf,List.drop_zero]
      rw [Nat.mod_eq_of_lt (by decide),EVM.selector]
    rw [sel,show (W.lit k).den ρ = k from Nat.mod_eq_of_lt (Nat.lt_trans small (by decide))])
  cases b <;> simp only [Fact.holds,e,ne_eq,flag_zero,decide_eq_true_eq,decide_eq_false_iff_not,
    Classical.not_not]

theorem way_method {p : Core.Spec} {m : Spec.Method} (mem : Way.method m ∈ ways p) : m ∈ p.methods := by
  unfold ways at mem
  split at mem
  all_goals
    simp only [List.mem_cons,List.mem_append,List.mem_map,reduceCtorEq,false_or,and_false,exists_false,or_false] at mem
    obtain ⟨x,hx,e⟩ := mem
    cases e; exact hx

theorem method_way {p : Core.Spec} {m : Spec.Method} (mem : m ∈ p.methods) : Way.method m ∈ ways p := by
  have here := List.mem_map_of_mem (f := Way.method) mem
  unfold ways
  split
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ here)
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ here))

/-- On this way no method has the selector. -/
theorem no_target {p : Core.Spec} (route : ∀ x ∈ Way.unknown.route p, x.holds ρ) :
    Abi.target p ρ.frame.data = none := by
  unfold Abi.target
  split
  · rfl
  refine List.find?_eq_none.mpr fun m mem => ?_
  have := route (.test (isSelector (methodID m.canonical)) false)
    (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_map_of_mem (f := fun m => Fact.test
      (isSelector (methodID (Spec.Method.canonical m))) false) mem)))
  have := of_decide_eq_false ((selector_test (methodID_lt _) false).mp this)
  simpa using this

theorem ways_cover (P : Package) (ρ : Val) :
    ∃ w ∈ ways P.spec, (∀ x ∈ w.route P.spec, x.holds ρ) ∧ w.claim P = P.claim ρ.frame.data ∧
      w.Meets P.spec ρ.frame.data := by
  by_cases short : ρ.frame.data.length < 4
  · have few := (brief_test (ρ := ρ) true).mpr (decide_eq_true short)
    have target : Abi.target P.spec ρ.frame.data = none := by unfold Abi.target; exact ite_eq_left short
    by_cases none_ : (ρ.frame.data = [] ∧ P.spec.receive.isSome = true) ∨ P.spec.receiver.isSome = true
    · have some_ : P.spec.receive.isSome = true := by
        rcases none_ with h | h
        · exact h.2
        · unfold Spec.receiver at h; split at h
          · exact h
          · cases h
      obtain ⟨m,e⟩ := Option.isSome_iff_exists.mp some_
      refine ⟨.receive m,?_,fun x mem => ?_,?_,target,fun _ => rfl⟩
      · unfold ways
        cases r : P.spec.receiver with
        | none => simp [e]
        | some m' =>
          have : m' = m := by unfold Spec.receiver at r; split at r; · exact Option.some.inj (r.symm.trans e)
                              · cases r
          simp [this]
      · rcases List.mem_append.mp mem with mem | mem
        · split at mem
          · cases mem
          next r =>
            rw [List.mem_singleton.mp mem]
            exact (empty_test true).mpr (decide_eq_true (none_.resolve_right r).1)
        · rw [List.mem_singleton.mp mem]; exact few
      · unfold Package.claim
        rw [target]
        exact (ite_eq_left (none_.imp (·.1) id)).symm
    · have closed : P.spec.receiver = none := Option.not_isSome_iff_eq_none.mp fun h => none_ (.inr h)
      have bare (e : ρ.frame.data = []) : P.spec.receive = none := Option.not_isSome_iff_eq_none.mp fun h => none_ (.inl ⟨e,h⟩)
      refine ⟨.brief,by unfold ways; rw [closed]; exact List.mem_cons_self,fun x mem => ?_,?_,target,fun input => ?_⟩
      · rcases List.mem_cons.mp mem with rfl | mem
        · exact few
        · exact filled_holds (fun h e => none_ (.inl ⟨e,h⟩)) x mem
      · unfold Package.claim
        rw [target,closed]
        change P.idle = if _ then _ else _
        split
        · next e =>
          unfold Package.bare
          rw [bare (e.resolve_right nofun)]; rfl
        · rfl
      · unfold Abi.input at input
        split at input
        · next e => exact (bare e).symm
        · rw [target,closed] at input; cases input
  have full : ρ.frame.data ≠ [] := fun e => short (by rw [e]; decide)
  have rest := filled_holds (p := P.spec) fun _ => full
  have size := (brief_test (ρ := ρ) false).mpr (decide_eq_false short)
  cases e : P.spec.methods.find? (fun m => methodID m.canonical = read 4 ρ.frame.data) with
  | none =>
    have target : Abi.target P.spec ρ.frame.data = none := by unfold Abi.target; rw [ite_eq_right short]; exact e
    have route : ∀ x ∈ Way.unknown.route P.spec, x.holds ρ := by
      intro x m
      have m : x ∈ Fact.test brief false :: ((P.spec.methods.map fun m =>
        Fact.test (isSelector (methodID m.canonical)) false) ++ filled P.spec) := m
      rcases List.mem_cons.mp m with rfl | m
      · exact size
      refine (List.mem_append.mp m).elim (fun m => ?_) (rest x)
      obtain ⟨y,my,rfl⟩ := List.mem_map.mp m
      have := List.find?_eq_none.mp e y my
      exact (selector_test (methodID_lt _) false).mpr (decide_eq_false (by simpa using this))
    cases r : P.spec.receiver with
    | some m =>
      refine ⟨.other m,by unfold ways; rw [r]; exact List.mem_cons_of_mem _ List.mem_cons_self,route,?_,target,fun _ => rfl⟩
      unfold Package.claim
      rw [target,r]; exact (ite_eq_left (.inr rfl)).symm
    | none =>
      refine ⟨.unknown,by unfold ways; rw [r]; exact List.mem_cons_of_mem _ List.mem_cons_self,route,?_,target,fun input => ?_⟩
      · unfold Package.claim
        rw [target,r]; exact (ite_eq_right fun h => h.elim full nofun).symm
      · unfold Abi.input at input
        rw [ite_eq_right full,target,r] at input; cases input
  | some y =>
    have target : Abi.target P.spec ρ.frame.data = some y := by unfold Abi.target; rw [ite_eq_right short]; exact e
    have hit := List.find?_some e
    refine ⟨.method y,method_way (List.mem_of_find?_eq_some e),?_,by unfold Package.claim; rw [target]; rfl,target,fun input => ?_⟩
    · intro x m
      rcases List.mem_cons.mp m with rfl | m
      · exact (selector_test (methodID_lt _) true).mpr (decide_eq_true (by simpa using hit))
      rcases List.mem_cons.mp m with rfl | m
      · exact size
      · exact rest x m
    · unfold Abi.input at input
      rw [ite_eq_right full,target] at input
      dsimp only at input
      split at input <;> cases input

end Exec

/-- What is known before the first instruction of a call on a contract that rests. -/
theorem Exec.begin_holds [Hash] {P : Package} {asked : List EVM.Bytes} {a : Address} {j : State} {f : World.Frame} {s : Spec.State}
    {left : Nat → Nat} (ready : P.Ready asked a j s left) (phys : Physical a f) (wf : (Exec.entryVal asked j f left).WF)
    {w : Exec.Way} (route : ∀ x ∈ w.route P.spec, x.holds (Exec.entryVal asked j f left)) :
    ∀ x ∈ w.begin P [], x.holds (Exec.entryVal asked j f left) := by
  intro x mem
  unfold Exec.Way.begin at mem
  rw [Exec.given_nil,List.nil_append] at mem
  refine (List.mem_append.mp mem).elim (Exec.known_holds (asked := asked) (left := left) wf (fun _ => ⟨s,?_,ready.valid⟩) x) (route x)
  change Storage.Represents P.layout asked (j.ledger.state.current f.owner) (P.cells s) left
  rw [phys.owner]
  exact ready.stands

/-- Everything a package certificate has to supply for its runtime. The first
part is computed, the last one is arithmetic. -/
structure Package.Runtime (P : Package) : Prop where
  size : P.runtime.length < modulus
  /-- Every table has a place in the storage, or an invariant determines it. -/
  complete : P.housed = true
  /-- The source says nothing about its ether. Otherwise the certificate is about open runs. -/
  owes : P.spec.owes = none
  explored : ∀ w ∈ Exec.ways P.spec, ∃ n ls,
    Exec.exec P.text n (w.begin P []).start = .ok ls ∧
    (∀ l ∈ ls, l.plain = true) ∧ (∀ l ∈ ls, l.Void ∨ l.state.need ≤ w.claim P) ∧ ∀ l ∈ ls, l.Good P

variable [H : Hash] {P : Package} {asked : List EVM.Bytes} {a : Address} {j : State}
  {f : World.Frame} {s : Spec.State} {left : Nat → Nat}

/-- Every call, at every gas budget, does what the specification says. -/
theorem Package.Runtime.call (cert : P.Runtime) (ready : P.Ready asked a j s left) (phys : Physical a f)
    (funds : f.value ≤ j.ledger.balance a) (ether : Sound.supply j.ledger.balance < modulus)
    (hashes : ∀ b ∈ Storage.hashed j (start j f), b ∈ asked)
    (safe : ¬ Storage.Collides H P.layout.risk asked) :
    ∃ o t, run j f = some o ∧ P.Meets asked j f s o t ∧ P.Ready asked a o.pending t left := by
  obtain ⟨w,mem,facts,claim,_⟩ := Exec.ways_cover P (Exec.entryVal asked j f left)
  obtain ⟨n,ls,ok,plain,bound,good⟩ := cert.explored w mem
  exact Exec.entry_sound ready phys funds ether cert.size cert.complete P.text_plain.1 P.text_plain.2 (P.text_for ready.code) hashes safe ok (Exec.begin_holds ready phys (Exec.entry_wf ready phys funds ether cert.size) facts) good
    plain (fun l m => claim ▸ bound l m)

theorem Package.Ready.enter (ready : P.Ready asked a j s left) (any : P.clock = none) (o : Opening) :
    P.Ready asked a (o.enter j) s left :=
  ⟨ready.code,ready.fixed,ready.stands,ready.valid,ready.keyed,ready.words,fun _ _ => Nat.two_pow_pos 256,fun _ _ => rfl,
    fun _ e => nomatch any.symm.trans e⟩

/-- Finite histories. Each call starts from the state the previous one left. -/
theorem Package.Runtime.history (cert : P.Runtime) (any : P.clock = none) (calls : List Invocation)
    (ready : P.Ready asked a j s) (phys : ∀ i ∈ calls, Physical a i.frame)
    (funds : ∀ i ∈ calls, i.frame.value ≤ j.ledger.balance a) (ether : Sound.supply j.ledger.balance < modulus)
    (hashes : ∀ b ∈ Storage.hashedSeries calls j, b ∈ asked)
    (safe : ¬ Storage.Collides H P.layout.risk asked) :
    ∃ receipts final last, series calls j = some (receipts,final) ∧
      Explains (fun j s => P.Ready asked a j s) (fun j s f o t => P.Meets asked j f s o t)
        calls j s receipts final last ∧ P.Ready asked a final last := by
  induction calls generalizing j s with
  | nil => exact ⟨[],j,s,rfl,.nil ready,ready⟩
  | cons i rest ih =>
    have here := phys i List.mem_cons_self
    have entered : P.Ready asked a (i.enter j) s := by
      unfold Invocation.enter; split
      · exact ready
      · exact ready.enter any _
    have same : (i.enter j).ledger.balance = j.ledger.balance := by unfold Invocation.enter; split <;> rfl
    have native : World.Calls.precompile i.frame.codeAt = false := by rw [here.code]; exact here.native
    simp only [Storage.hashedSeries,List.mem_append] at hashes
    obtain ⟨o,t,ran,meets,ready'⟩ := cert.call entered here (by rw [same]; exact funds i List.mem_cons_self) (by rw [same]; exact ether) (fun b m => hashes b (.inl (by
      rw [Storage.runGame_asked H native]; exact m))) safe
    rw [ran] at hashes
    have kept : o.pending.ledger.balance = j.ledger.balance := by
      cases meets with
      | short _ out | static _ _ out => rw [out]; exact same
      | failed _ _ _ back => rw [back]; exact same
      | done _ _ _ _ _ kept => exact kept.balance.trans same
    obtain ⟨receipts,final,last,tail,explains,done⟩ :=
      ih ready' (fun k m => phys k (List.mem_cons_of_mem _ m)) (fun k m => by rw [kept]; exact funds k (List.mem_cons_of_mem _ m))
        (by rw [kept]; exact ether) (fun b m => hashes b (.inr m))
    exact ⟨o :: receipts,final,last,by simp [series,ran,tail],
      .cons ready entered ran meets explains,done⟩

end Hence.Core
