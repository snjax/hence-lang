import Hence.Core.Exec.CheckCalls
import Hence.Core.Sound.Likely

/-! The theorem about a contract among foreign code, from the checks of its bytes.

It covers contracts that call others and contracts with loops. A contract that creates others
belongs to a family and needs the packages of its children. -/
namespace Hence.Core
open EVM World.Execution Sound Exec

/-- A frame calls others only while its contract is locked, or before it has changed anything. -/
theorem Package.Checked.steady {P : Package} (cert : P.Checked) : Open.Steady P := by
  intro _ asked me j f φ vs p t e path fair act
  obtain ⟨⟨_,c,σ,s,ls,hot,hs,new,_,_,_,set,stage,none_,_,_,shown,past,_⟩,_⟩ := reaches cert e path fair
  have go := Sound.top_enter act
  cases stage.turn set.toScene set.known (set.image stage.at_) (by rw [question_enter go]; nofun) set.asks shown past
      none_ with
  | short x => rw [go] at x; contradiction
  | stop _ _ _ _ _ x => rw [go] at x; contradiction
  | go x => rw [go] at x; contradiction
  | @call _ y m _ _ x _ _ _ _ _ same _ _ _ phase =>
    have x : Action.enter t = .enter (ticket p m) := by
      rcases x with x | ⟨_,_,x,_⟩
      · exact go.symm.trans x
      · rw [go] at x; contradiction
    cases x
    refine ⟨fun own => same.symm.trans own,?_⟩
    rcases phase with ⟨_,x | ⟨_,x⟩⟩ | ⟨_,_,_,_,_,_,x⟩
    · exact ⟨_,entry_at.mpr x,nofun⟩
    · exact ⟨_,entry_at.mpr x,fun _ h => h⟩
    · exact ⟨_,entry_at.mpr x,nofun⟩

/-- The contract alone, as a family of one. -/
def Package.alone (P : Package) (init : Bytes) (need : Nat) : List Child := [⟨P.spec.name,P,init,need⟩]

/-- Every history of the contract follows its specification, whatever other code runs in between
and between whose calls. -/
theorem Package.Checked.whole {P : Package} {init : Bytes} {need : Nat} (cert : P.Checked)
    (built : P.Built init need) (isolated : P.Isolated init) (affordable : P.Affordable init need)
    (endowed : P.Endowed init need (P.alone init need)) (wire : Abi.static P.spec = true) (code : P.runtime ≠ [])
    (childless : P.children = []) : Open.Guarantee (P.alone init need) := by
  have one {Q : Child → Prop} (h : Q ⟨P.spec.name,P,init,need⟩) : ∀ C ∈ P.alone init need, Q C := fun C m => by
    rw [List.mem_singleton.mp m]; exact h
  refine Open.Certificate.guarantee ⟨by simp [Package.alone],one cert.frames,one built.constructor,one isolated,
    one affordable,one endowed,one wire,one code,one ?_⟩ (one cert.steady)
  intro x m
  dsimp only at m
  rw [childless] at m
  cases m

end Hence.Core
