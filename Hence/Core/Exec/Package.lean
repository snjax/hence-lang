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

/-- Where empty calldata has a method of its own, the other runs leave it out. -/
def filled (p : Core.Spec) : Route := if p.receive.isSome then [.test Exec.empty false] else []

def Way.route (p : Core.Spec) : Way → Route
  | .brief => .test Exec.brief true :: filled p
  | .unknown => .test Exec.brief false ::
      (p.methods.map fun m => .test (isSelector (methodID m.canonical)) false) ++ filled p
  | .method m => .test (isSelector (methodID m.canonical)) true :: .test Exec.brief false :: filled p
  | .receive _ => [.test Exec.empty true,.test Exec.brief true]

def ways (p : Core.Spec) : List Way :=
  .brief :: .unknown :: (p.methods.map .method ++ p.receive.toList.map .receive)

def Way.claim (P : Package) : Way → Nat
  | .method m => (P.gas.lookup m.canonical).getD 0
  | .receive _ => P.bare
  | _ => P.idle

/-- The method that the selector names. -/
def Way.method? : Way → Option Spec.Method
  | .method m => some m
  | _ => none

/-- What each method may expect of its arguments, by signature. -/
abbrev Needs := List (String × Law)

/-- The same as facts about the calldata, known before the first instruction. -/
def Way.given (N : Needs) : Way → Route
  | .method m => match N.lookup m.canonical with
    | some l => [.law l ((List.range (Abi.words m.inputs)).map fun i => .word .data (4+32*i))]
    | none => []
  | _ => []

/-- Everything that is known before the first instruction. -/
def Way.begin (P : Package) (N : Needs) (w : Way) : Route := w.given N ++ P.known ++ w.route P.spec

theorem given_nil (w : Way) : w.given [] = [] := by cases w <;> rfl

/-- The arguments in this calldata are what the method expects. -/
def Needs.Hold (N : Needs) (p : Core.Spec) (data : EVM.Bytes) : Prop :=
  ∀ m l, Abi.target p data = some m → N.lookup m.canonical = some l → l.holds (Abi.head data (Abi.words m.inputs)) 0

theorem Needs.none (p : Core.Spec) (data : EVM.Bytes) : Needs.Hold [] p data := fun _ _ _ h => nomatch h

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

theorem ways_cover (P : Package) (ρ : Val) :
    ∃ w ∈ ways P.spec, (∀ x ∈ w.route P.spec, x.holds ρ) ∧ w.claim P = P.claim ρ.frame.data ∧
      Abi.target P.spec ρ.frame.data = w.method? := by
  unfold Package.claim Abi.target
  by_cases short : ρ.frame.data.length < 4
  · rw [ite_eq_left short]
    have few := (brief_test (ρ := ρ) true).mpr (decide_eq_true short)
    by_cases none_ : ρ.frame.data = [] ∧ P.spec.receive.isSome = true
    · obtain ⟨none_,some_⟩ := none_
      obtain ⟨m,e⟩ := Option.isSome_iff_exists.mp some_
      refine ⟨.receive m,by simp [ways,e],fun x mem => ?_,(ite_eq_left none_).symm,rfl⟩
      rcases List.mem_cons.mp mem with rfl | mem
      · exact (empty_test true).mpr (decide_eq_true none_)
      · rw [List.mem_singleton.mp mem]; exact few
    · refine ⟨.brief,List.mem_cons_self,fun x mem => ?_,?_,rfl⟩
      · rcases List.mem_cons.mp mem with rfl | mem
        · exact few
        · exact filled_holds (fun h e => none_ ⟨e,h⟩) x mem
      · change P.idle = if _ then _ else _
        split
        · next e =>
          unfold Package.bare
          rw [ite_eq_right fun h => none_ ⟨e,h⟩]
        · rfl
  rw [ite_eq_right short]
  have full : ρ.frame.data ≠ [] := fun e => short (by rw [e]; decide)
  have rest := filled_holds (p := P.spec) fun _ => full
  have size := (brief_test (ρ := ρ) false).mpr (decide_eq_false short)
  cases e : P.spec.methods.find? (fun m => methodID m.canonical = read 4 ρ.frame.data) with
  | none =>
    refine ⟨.unknown,List.mem_cons_of_mem _ List.mem_cons_self,?_,(ite_eq_right full).symm,rfl⟩
    intro x m
    have m : x ∈ Fact.test brief false :: ((P.spec.methods.map fun m =>
      Fact.test (isSelector (methodID m.canonical)) false) ++ filled P.spec) := m
    rcases List.mem_cons.mp m with rfl | m
    · exact size
    refine (List.mem_append.mp m).elim (fun m => ?_) (rest x)
    obtain ⟨y,my,rfl⟩ := List.mem_map.mp m
    have := List.find?_eq_none.mp e y my
    exact (selector_test (methodID_lt _) false).mpr (decide_eq_false (by simpa using this))
  | some y =>
    have hit := List.find?_some e
    refine ⟨.method y,List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_append_left _ (List.mem_map_of_mem (List.mem_of_find?_eq_some e)))),?_,rfl,rfl⟩
    intro x m
    rcases List.mem_cons.mp m with rfl | m
    · exact (selector_test (methodID_lt _) true).mpr (decide_eq_true (by simpa using hit))
    rcases List.mem_cons.mp m with rfl | m
    · exact size
    · exact rest x m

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
