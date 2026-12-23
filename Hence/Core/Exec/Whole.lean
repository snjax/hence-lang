import Hence.Core.Exec.CheckCalls
import Hence.Core.Sound.Likely

/-! The theorem about a contract among foreign code, from the checks of its bytes.

It covers contracts that call others or create others, and contracts with loops. A contract that
creates others belongs to a family with the packages of its children, and so does one that relies on
certified callees. -/
namespace Hence.Core
open EVM World.Execution Sound Exec

/-- A frame calls others only while its contract is locked, or before it has changed anything. -/
theorem Package.Checked.steady {P : Package} (cert : P.Checked) : Open.Steady P := by
  intro _ asked me j f φ vs p t e path fair act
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

/-- Computed: whatever a member creates is a member with the same initcode. -/
def _root_.Hence.Core.Child.raised (C : Child) (cs : List Child) : Bool :=
  C.package.children.all fun x => cs.any fun D => decide ((D.name,D.init) = x)

/-- Computed: every callee whose guarantee the proof used is a member with this specification. -/
def _root_.Hence.Core.Child.backed (C : Child) (cs : List Child) : Bool :=
  C.package.peers.all fun x => cs.any fun D => decide (D.name = x.1) && decide (D.package.spec = x.2)

/-- Computed: a contract with such callees stays inside the modelled instructions, even if it was
deployed with a wrong one. -/
def _root_.Hence.Core.Child.confined (C : Child) : Bool := C.package.peers.isEmpty || C.package.contained

/-- Computed: names differ, whatever a member creates or relies on is a member too, and every
operation has room for the constructors of the children. -/
def _root_.Hence.Core.Child.related (cs : List Child) : Bool :=
  decide (cs.map (·.name)).Nodup &&
  cs.all fun C => decide (C.package.Endowed C.init C.need cs) && C.raised cs && C.backed cs && C.confined

/-- Every history of these contracts follows their specifications, whatever other code runs in
between and between whose calls. The contracts may create each other. From its birth on a child
follows its own specification, whoever created it. A contract that relies on certified callees
follows its specification while these belong to the family, see `Open.Explained`. -/
theorem _root_.Hence.Core.Child.family {cs : List Child} (each : ∀ C ∈ cs, C.Holds)
    (related : Child.related cs = true) : Open.Guarantee cs := by
  simp only [Child.related,Child.raised,Child.backed,Child.confined,Bool.and_eq_true,Bool.or_eq_true,
    List.all_eq_true,List.any_eq_true,decide_eq_true_eq,List.isEmpty_iff] at related
  obtain ⟨names,related⟩ := related
  exact Open.Certificate.guarantee ⟨names,fun C m => (each C m).runtime.frames,fun C m => (each C m).built.constructor,
    fun C m => (each C m).isolated,fun C m => (each C m).affordable,fun C m => (related C m).1.1.1,
    fun C m => (each C m).wire,fun C m => (each C m).code,fun C m => (related C m).1.1.2,
    fun C m => (related C m).1.2,fun C m => (related C m).2⟩
    fun C m => (each C m).runtime.steady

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
