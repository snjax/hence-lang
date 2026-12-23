import Hence.Core.Exec.CheckCalls
import Hence.Core.Sound.Likely

/-! The theorem about a contract among foreign code, from the checks of its bytes.

It covers contracts that call others or create others, and contracts with loops. A contract that
creates others belongs to a family with the packages of its children. -/
namespace Hence.Core
open EVM World.Execution Sound Exec

/-- What the bytes of one contract prove, whatever family it belongs to. -/
structure _root_.Hence.Core.Child.Holds (C : Child) : Prop where
  runtime : C.package.Checked
  built : C.package.Built C.init C.need
  isolated : C.package.Isolated C.init
  affordable : C.package.Affordable C.init C.need
  wire : Abi.static C.package.spec = true
  code : C.package.runtime ≠ []

theorem _root_.Hence.Core.Child.Holds.of {name : String} {P : Package} {init : Bytes} {need n : Nat} (runtime : P.Checked)
    (built : P.Built init need) (apart : isolated (Code.ofBytes init) n {} = true) (affordable : P.Affordable init need)
    (wire : Abi.static P.spec = true) (code : P.runtime.isEmpty = false) : Child.Holds ⟨name,P,init,need⟩ :=
  ⟨runtime,built,Package.Isolated.of_check apart,affordable,wire,fun e : P.runtime = [] => by simp [e] at code⟩

/-- Computed: names differ, whatever a member creates is a member with the same initcode, and every
operation has room for the constructors of the children. -/
def _root_.Hence.Core.Child.related (cs : List Child) : Bool :=
  decide (cs.map (·.name)).Nodup &&
  cs.all fun C => decide (C.package.Endowed C.init C.need cs) &&
    C.package.children.all fun x => cs.any fun D => decide ((D.name,D.init) = x)

/-- Every history of these contracts follows their specifications, whatever other code runs in
between and between whose calls. The contracts may create each other. From its birth on a child
follows its own specification, whoever created it. -/
theorem _root_.Hence.Core.Child.family {cs : List Child} (each : ∀ C ∈ cs, C.Holds)
    (related : Child.related cs = true) : Open.Guarantee cs := by
  simp only [Child.related,Bool.and_eq_true,List.all_eq_true,List.any_eq_true,decide_eq_true_eq] at related
  obtain ⟨names,related⟩ := related
  exact Open.whole _ ⟨names,fun C m => (each C m).runtime.frames,fun C m => (each C m).built.constructor,
    fun C m => (each C m).isolated,fun C m => (each C m).affordable,fun C m => (related C m).1,
    fun C m => (each C m).wire,fun C m => (each C m).code,fun C m => (related C m).2⟩

/-- The contract alone, as a family of one. -/
def Package.alone (P : Package) (init : Bytes) (need : Nat) : List Child := [⟨P.spec.name,P,init,need⟩]

/-- The contract with the others of its family. Each of them comes with its source text. -/
theorem _root_.Hence.Core.Child.with_others {P : Package} {init : Bytes} {need : Nat} {others : List (String × Child)}
    (mine : Child.Holds ⟨P.spec.name,P,init,need⟩) (rest : ∀ x ∈ others, x.2.Holds)
    (related : Child.related (P.alone init need ++ others.map (·.2)) = true) :
    Open.Guarantee (P.alone init need ++ others.map (·.2)) := by
  refine Child.family (fun C m => ?_) related
  rcases List.mem_append.mp m with m | m
  · rw [List.mem_singleton.mp m]; exact mine
  · obtain ⟨x,there,rfl⟩ := List.mem_map.mp m
    exact rest x there

end Hence.Core
