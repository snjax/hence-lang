import FormalEVM.Stable.Scale
import FormalEVM.Stable.Storage

namespace FormalEVM.Stable.Setup
open EVM DSL.Examples.Stable
set_option maxRecDepth 16000
attribute [local irreducible] scratch arg

def start (d : Route) : Frame := ⟨565,[d.input,d.output,d.third],[]⟩
def touched (d : Route) (st : Storage.State) :=
  ((st.touch d.input).touch d.output).touch d.third

def startPrice (d : Route) (i : Input) (s : DSL.State) (st : Storage.State) :=
  priceStart (d.x s) (d.y s) (d.z s) (arg i 4 * unit d.input) d.input d.output
    (st.current d.input) (st.current d.output) (unit d.output)

variable (i : Input) (e : Storage.Env) {st : Storage.State} {s : DSL.State} (d : Route)

theorem firstLoad (rep : StorageRep st s) :
    ∃ g, Storage.Plain code i e (start d) st g
      ⟨if d.x s = 0 then 54 else 585,[d.x s,d.output,d.third],
        scratch [0,0,0,0,d.input,0,st.current d.input]⟩ (st.touch d.input) := by
  have addr : d.input < 2^160 := by cases d <;> decide
  have load := Storage.join (first i e st d.input d.output d.third)
    (Storage.loadStep rfl (by simp))
  have path := Storage.join load (testX i e _ _ _ _ _)
  rw [show scratch [] = [] by unfold scratch; rfl] at path
  rw [ite_eq_left (by decide : 128 < 256),rep.coin _ addr,V1.unpackLow _ (rep.balance _ addr)] at path
  rw [rep.coin _ addr]
  exact ⟨_,path⟩

theorem secondLoad (rep : StorageRep st s) :
    ∃ g, Storage.Plain code i e
      ⟨585,[d.x s,d.output,d.third],scratch [0,0,0,0,d.input,0,st.current d.input]⟩
      (st.touch d.input) g
      ⟨if d.y s = 0 then 54 else 607,[d.y s,d.third],
        scratch [d.x s,0,0,0,d.input,d.output,st.current d.input,st.current d.output]⟩
      ((st.touch d.input).touch d.output) := by
  have addr : d.output < 2^160 := by cases d <;> decide
  have load := Storage.join
    (second i e (st.touch d.input) (d.x s) d.output d.third d.input (st.current d.input))
    (Storage.loadStep rfl (by simp))
  have path := Storage.join load (testY i e _ _ _ _ _ _ _)
  rw [show (st.touch d.input).current d.output = st.current d.output from rfl,
    ite_eq_left (by decide : 128 < 256),rep.coin _ addr,V1.unpackLow _ (rep.balance _ addr)] at path
  rw [rep.coin _ addr]
  exact ⟨_,path⟩

theorem thirdLoad (rep : StorageRep st s) :
    ∃ g, Storage.Plain code i e
      ⟨607,[d.y s,d.third],
        scratch [d.x s,0,0,0,d.input,d.output,st.current d.input,st.current d.output]⟩
      ((st.touch d.input).touch d.output) g
      ⟨if d.z s = 0 then 54 else 622,[d.z s],
        scratch [d.x s,d.y s,0,0,d.input,d.output,st.current d.input,st.current d.output]⟩
      (touched d st) := by
  let after := (st.touch d.input).touch d.output
  have addr : d.third < 2^160 := by cases d <;> decide
  have load := Storage.join
    (third i e after (d.y s) d.third (d.x s) d.input d.output (st.current d.input) (st.current d.output))
    (Storage.loadStep rfl (by simp))
  have path := Storage.join load (testZ i e _ _ _)
  rw [show after.current d.third = st.current d.third from rfl,ite_eq_left (by decide : 128 < 256),
    rep.coin _ addr,V1.unpackLow _ (rep.balance _ addr)] at path
  exact ⟨_,path⟩

def Liquid (d : Route) (s : DSL.State) := 0 < d.x s ∧ 0 < d.y s ∧ 0 < d.z s

theorem load (rep : StorageRep st s) :
    (¬ Liquid d s ∧ ∃ g stack m t, stack.length ≤ 3 ∧
       Storage.Plain code i e (start d) st g ⟨54,stack,m⟩ t) ∨
    (Liquid d s ∧ ∃ g, Storage.Plain code i e (start d) st g
       (startPrice d i s st) (touched d st)) := by
  obtain ⟨_,x⟩ := firstLoad i e d rep
  by_cases a : d.x s = 0
  · rw [ite_eq_left a] at x
    exact .inl ⟨fun h => by have := h.1; omega,_,_,_,_,by simp,x⟩
  rw [ite_eq_right a] at x
  obtain ⟨_,y⟩ := secondLoad i e d rep
  have xy := Storage.join x y
  by_cases b : d.y s = 0
  · rw [ite_eq_left b] at xy
    exact .inl ⟨fun h => by have := h.2.1; omega,_,_,_,_,by simp,xy⟩
  rw [ite_eq_right b] at xy
  obtain ⟨_,z⟩ := thirdLoad i e d rep
  have xyz := Storage.join xy z
  by_cases c : d.z s = 0
  · rw [ite_eq_left c] at xyz
    exact .inl ⟨fun h => by have := h.2.2; omega,_,_,_,_,by simp,xyz⟩
  rw [ite_eq_right c] at xyz
  obtain ⟨_,path⟩ := scale (a := d.input) (b := d.output) i e (touched d st)
    (d.x s) (d.y s) (d.z s) (st.current d.input) (st.current d.output)
    (by cases d <;> decide) (by cases d <;> decide)
  exact .inr ⟨by unfold Liquid; omega,_,Storage.join xyz path⟩

end FormalEVM.Stable.Setup
