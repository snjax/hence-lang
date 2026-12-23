import Hence.Core.Exec.Entry

/-! One symbolic run per selector, one for unknown selectors and one for
calldata without a selector cover every input. Histories follow by induction. -/
namespace Hence.Core
open EVM World World.Execution

namespace Exec

def selectorWord : W := .bin .shr (.lit 224) (.word .data 0)
def brief : W := .bin .lt (.size .data) (.lit 4)
def isSelector (k : Nat) : W := .bin .eq (.lit k) selectorWord

inductive Way where
  | brief
  | unknown
  | method (m : Spec.Method)

def Way.route (p : Core.Spec) : Way → Route
  | .brief => [.test Exec.brief true]
  | .unknown => .test Exec.brief false ::
      p.methods.map fun m => .test (isSelector (methodID m.canonical)) false
  | .method m => [.test (isSelector (methodID m.canonical)) true,.test Exec.brief false]

def ways (p : Core.Spec) : List Way := .brief :: .unknown :: p.methods.map .method

def Way.claim (P : Package) : Way → Nat
  | .method m => (P.gas.lookup m.canonical).getD 0
  | _ => P.idle

variable [H : Hash] {ρ : Val}

theorem brief_test (b : Bool) :
    (Fact.test brief b).holds ρ ↔ (decide (ρ.frame.data.length < 4) = b) := by
  have e : Exec.brief.den ρ = flag (ρ.frame.data.length < 4) := flag_congr (by
    rw [show (W.lit 4).den ρ = 4 from Nat.mod_eq_of_lt (by decide)]; exact Iff.rfl)
  cases b <;> simp only [Fact.holds,e,ne_eq,flag_zero,decide_eq_true_eq,decide_eq_false_iff_not,
    Classical.not_not]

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
    ∃ w ∈ ways P.spec, (∀ x ∈ w.route P.spec, x.holds ρ) ∧ w.claim P = P.claim ρ.frame.data := by
  unfold Package.claim Abi.target
  by_cases short : ρ.frame.data.length < 4
  · refine ⟨.brief,List.mem_cons_self,?_,by rw [ite_eq_left short]; rfl⟩
    intro x m
    rw [List.mem_singleton.mp m]
    exact (brief_test true).mpr (decide_eq_true short)
  rw [ite_eq_right short]
  have size := (brief_test (ρ := ρ) false).mpr (decide_eq_false short)
  cases e : P.spec.methods.find? (fun m => methodID m.canonical = read 4 ρ.frame.data) with
  | none =>
    refine ⟨.unknown,List.mem_cons_of_mem _ List.mem_cons_self,?_,rfl⟩
    intro x m
    rcases List.mem_cons.mp m with rfl | m
    · exact size
    obtain ⟨y,my,rfl⟩ := List.mem_map.mp m
    have := List.find?_eq_none.mp e y my
    exact (selector_test (methodID_lt _) false).mpr (decide_eq_false (by simpa using this))
  | some y =>
    have hit := List.find?_some e
    refine ⟨.method y,List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_map_of_mem (List.mem_of_find?_eq_some e))),?_,rfl⟩
    intro x m
    rcases List.mem_cons.mp m with rfl | m
    · exact (selector_test (methodID_lt _) true).mpr (decide_eq_true (by simpa using hit))
    · rw [List.mem_singleton.mp m]; exact size

end Exec

/-- Everything a package certificate has to supply for its runtime. The first
part is computed, the last one is arithmetic. -/
structure Package.Runtime (P : Package) : Prop where
  size : P.runtime.length < modulus
  explored : ∀ w ∈ Exec.ways P.spec, ∃ n ls,
    Exec.exec (Exec.Code.ofBytes P.runtime) n (w.route P.spec).start = .ok ls ∧
    (∀ l ∈ ls, l.plain = true) ∧ (∀ l ∈ ls, l.Void ∨ l.state.need ≤ w.claim P) ∧ ∀ l ∈ ls, l.Good P

variable [H : Hash] {P : Package} {asked : List EVM.Bytes} {a : Address} {j : State}
  {f : World.Frame} {s : Spec.State}

/-- Every call, at every gas budget, does what the specification says. -/
theorem Package.Runtime.call (cert : P.Runtime) (ready : P.Ready asked a j s) (phys : Physical a f)
    (hashes : ∀ b ∈ Storage.hashed j (start j f), b ∈ asked)
    (safe : ¬ Storage.Collides H P.layout.fieldBits asked) :
    ∃ o t, run j f = some o ∧ P.Meets asked j f s o t ∧ P.Ready asked a o.pending t := by
  obtain ⟨w,mem,facts,claim⟩ := Exec.ways_cover P (Exec.entryVal asked j f)
  obtain ⟨n,ls,ok,plain,bound,good⟩ := cert.explored w mem
  exact Exec.entry_sound ready phys cert.size rfl rfl (Exec.Code.ofBytes_self _) hashes safe ok facts good
    plain (fun l m => claim ▸ bound l m)

theorem Package.Ready.enter (ready : P.Ready asked a j s) (any : P.clock = none) (o : Opening) :
    P.Ready asked a (o.enter j) s :=
  ⟨ready.code,ready.stands,ready.valid,ready.words,fun _ _ => Nat.two_pow_pos 256,
    fun _ e => nomatch any.symm.trans e⟩

/-- Finite histories. Each call starts from the state the previous one left. -/
theorem Package.Runtime.history (cert : P.Runtime) (any : P.clock = none) (calls : List Invocation)
    (ready : P.Ready asked a j s) (phys : ∀ i ∈ calls, Physical a i.frame)
    (hashes : ∀ b ∈ Storage.hashedSeries calls j, b ∈ asked)
    (safe : ¬ Storage.Collides H P.layout.fieldBits asked) :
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
    have native : World.Calls.precompile i.frame.codeAt = false := by rw [here.code]; exact here.native
    simp only [Storage.hashedSeries,List.mem_append] at hashes
    obtain ⟨o,t,ran,meets,ready'⟩ := cert.call entered here (fun b m => hashes b (.inl (by
      rw [Storage.runGame_asked H native]; exact m))) safe
    rw [ran] at hashes
    obtain ⟨receipts,final,last,tail,explains,done⟩ :=
      ih ready' (fun k m => phys k (List.mem_cons_of_mem _ m)) (fun b m => hashes b (.inr m))
    exact ⟨o :: receipts,final,last,by simp [series,ran,tail],
      .cons ready entered ran meets explains,done⟩

end Hence.Core
