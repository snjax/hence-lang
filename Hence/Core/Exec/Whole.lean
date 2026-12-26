import Hence.Core.Exec.CheckCalls
import Hence.Core.Sound.Elsewhere
import Hence.Core.Sound.Likely

/-! The theorem about a contract among foreign code, from the checks of its bytes.

It covers contracts that call others or create others, and contracts with loops. A contract that
creates others belongs to a family with the packages of its children, and so does one that relies on
certified callees. -/
namespace Hence.Core
open EVM World.Execution Sound Exec

/-- What the bytes of one contract prove, whatever family it belongs to. -/
structure _root_.Hence.Core.Child.Holds (C : Child) : Prop where
  runtime : C.package.Checked
  built : C.package.Built C.init C.need
  alone : C.package.Alone C.init
  affordable : C.package.Affordable C.init C.need
  wire : Abi.static C.package.spec = true
  code : C.package.runtime ≠ []

theorem _root_.Hence.Core.Child.Holds.of {name : String} {P : Package} {init : Bytes} {need n : Nat} (runtime : P.Checked)
    (built : P.Built init need) (alone : alone (Code.ofBytes init) n (initRoute init.length).start = true) (affordable : P.Affordable init need)
    (wire : Abi.static P.spec = true) (code : P.runtime.isEmpty = false) : Child.Holds ⟨name,P,init,need⟩ :=
  ⟨runtime,built,Package.Alone.of_check alone,affordable,wire,fun e : P.runtime = [] => by simp [e] at code⟩

/-- Computed: whatever a member creates is a member with the same initcode. -/
def _root_.Hence.Core.Child.raised (C : Child) (cs : List Child) : Bool :=
  C.package.children.all fun x => cs.any fun D => decide ((D.name,D.init) = x)

/-- Computed: every callee whose guarantee the proof used is a member with this specification. -/
def _root_.Hence.Core.Child.backed (C : Child) (cs : List Child) : Bool :=
  C.package.peers.all fun x => cs.any fun D => decide (D.name = x.1) && decide (D.package.spec = x.2)

/-- Computed: a contract that relies on others stays inside the modelled instructions, even if it was
deployed with a wrong callee or got an answer that breaks an assumption. -/
def _root_.Hence.Core.Child.confined (C : Child) : Bool := decide C.package.Unaided || C.package.contained

/-- Computed: names differ, whatever a member creates or relies on is a member too, and every
operation has room for the constructors of the children. -/
def _root_.Hence.Core.Child.related (cs : List Child) : Bool :=
  decide (cs.map (·.name)).Nodup &&
  cs.all fun C => decide (C.package.Endowed C.init C.need cs) && C.raised cs && C.backed cs && C.confined

theorem _root_.Hence.Core.Child.certified {cs : List Child} (each : ∀ C ∈ cs, C.Holds)
    (related : Child.related cs = true) : Open.Certificate cs := by
  simp only [Child.related,Child.raised,Child.backed,Child.confined,Bool.and_eq_true,Bool.or_eq_true,
    List.all_eq_true,List.any_eq_true,decide_eq_true_eq] at related
  obtain ⟨names,related⟩ := related
  exact ⟨names,fun C m => (each C m).runtime.frames,fun C m => (each C m).built.constructor,
    fun C m => (each C m).alone,fun C m => (each C m).affordable,fun C m => (related C m).1.1.1,
    fun C m => (each C m).wire,fun C m => (each C m).code,fun C m => (each C m).built.formed,
    fun C m => (related C m).1.1.2,
    fun C m => (related C m).1.2,fun C m => (related C m).2,
    fun C m => let ⟨_,h⟩ := (each C m).runtime; Package.determined h.complete,
    fun C m => let ⟨_,h⟩ := (each C m).runtime; Package.confined h.complete⟩

/-- Every history of these contracts follows their specifications, whatever other code runs in
between and between whose calls. The contracts may create each other. From its birth on a child
follows its own specification, whoever created it. A contract that relies on certified callees
follows its specification while these belong to the family, see `Open.Explained`. -/
theorem _root_.Hence.Core.Child.family {cs : List Child} (each : ∀ C ∈ cs, C.Holds)
    (related : Child.related cs = true) : Open.Guarantee cs :=
  Open.whole _ (Child.certified each related)

/-- The contract alone, as a family of one. -/
def Package.alone (P : Package) (init : Bytes) (need : Nat) : List Child := [⟨P.spec.name,P,init,need⟩]

private theorem every {P : Package} {init : Bytes} {need : Nat} {others : List (String × Child)}
    (mine : Child.Holds ⟨P.spec.name,P,init,need⟩) (rest : ∀ x ∈ others, x.2.Holds) :
    ∀ C ∈ P.alone init need ++ others.map (·.2), C.Holds := by
  intro C m
  rcases List.mem_append.mp m with m | m
  · rw [List.mem_singleton.mp m]; exact mine
  · obtain ⟨x,there,rfl⟩ := List.mem_map.mp m
    exact rest x there

/-- The contract with the others of its family. Each of them comes with its source text. -/
theorem _root_.Hence.Core.Child.with_others {P : Package} {init : Bytes} {need : Nat} {others : List (String × Child)}
    (mine : Child.Holds ⟨P.spec.name,P,init,need⟩) (rest : ∀ x ∈ others, x.2.Holds)
    (related : Child.related (P.alone init need ++ others.map (·.2)) = true) :
    Open.Guarantee (P.alone init need ++ others.map (·.2)) :=
  Child.family (every mine rest) related

/-- Where the libraries of the same contracts are. -/
theorem _root_.Hence.Core.Child.elsewhere {P : Package} {init : Bytes} {need : Nat} {others : List (String × Child)}
    (mine : Child.Holds ⟨P.spec.name,P,init,need⟩) (rest : ∀ x ∈ others, x.2.Holds)
    (related : Child.related (P.alone init need ++ others.map (·.2)) = true)
    (separate : Open.Separate (P.alone init need ++ others.map (·.2))) :
    Open.Elsewhere (P.alone init need ++ others.map (·.2)) :=
  (Child.certified (every mine rest) related).elsewhere separate

end Hence.Core
