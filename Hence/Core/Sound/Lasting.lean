import Hence.Core.Sound.Open

/-! What has lasted.

The log of a history also contains what was undone again. Here one address `a` is followed. From the log
only this is taken: its creation, and the calls of the contract that succeeded, if no caller reverted later.
A call that came while the contract was running itself stands with the outer call.

`History.Keeps` follows the rules of `History`, one line for each. It adds nothing to them, and
`History.keeps` shows that every history has such a list. -/
namespace Hence.Core.Open
open EVM (Bytes Hash modulus)
open World hiding Bytes
open World.Calls World.Execution Storage Sound

/-- This created a contract at the address `a`. -/
def Deed.Creates (a : Address) : Deed → Prop
  | .visit _ => False
  | .birth _ o b => o.me = a ∧ ∃ k, b = some (.created k)
  | .child _ _ _ v => v.fresh = a ∧ v.reply (.create "" [] [] 0) ≠ .failed

/-- One event of a contract that lasted. -/
inductive Lasted where
  /-- Its creation. -/
  | made (d : Deed)
  /-- A call, with those that came in during it, in the order in which they ended. -/
  | call (v : Visit) (inside : List Visit)

/-- All calls in the order in which they ended. -/
def visits : List Lasted → List Visit
  | [] => []
  | .made _ :: g => visits g
  | .call v inside :: g => inside ++ v :: visits g

open Classical in
noncomputable def Deed.created (a : Address) (d : Deed) : List Lasted := if d.Creates a then [.made d] else []

open Classical in
/-- What happened during a call lasts if the call succeeded. -/
noncomputable def lasts (b : Outcome) (g : List Lasted) : List Lasted := if b.exit.success = true then g else []

open Classical in
/-- The calls `g` happened during `v`. If `v` is a call of the contract itself, they stand with it. -/
noncomputable def Visit.outer (a : Address) (v : Visit) (g : List Lasted) : List Lasted := if v.frame.owner = a then [.call v (visits g)] else g

section
variable [H : Hash] {cs : List Child} {asked : List Bytes} (a : Address)

mutual

inductive Own.Keeps : ∀ {i : State} {r : Ours} {p : Process} {l : List Deed} {vs : List Talk} {x : Bool} {b : Outcome} {s : Ours},
    Own cs asked i r p l vs x b s → List Lasted → Prop
  | halt {i r p e left} (act : LocalCreate.step p = .halt e left) : Own.Keeps (.halt (entry := i) (r := r) act) []
  | lost {i r s p} (act : Lost r p) (b : Outcome) : Own.Keeps (.lost (entry := i) (s := s) act b) []
  | next {i r s p q l vs x b g} (act asks) (rest : Own cs asked i r q l vs x b s) (after : Own.Keeps rest g) :
      Own.Keeps (.next (p := p) act asks rest) g
  | adopt {i r s p q l vs x b C data value g} (ours : Adopts cs p q C data value) (act asks)
      (rest : Own cs asked i (if raised p q = .failed then r else ((Talk.mk p (.created q)).fresh,C) :: r) q l vs x b s)
      (after : Own.Keeps rest g) : Own.Keeps (.adopt ours act asks rest) (Deed.created a (.child C data value ⟨p,.created q⟩) ++ g)
  | call {i r r' s p t b o l l' vs x g g'} (act) (child : Called cs asked r t.entry t.child l b r')
      (rest : Own cs asked i (settle ⟨t.entry,r⟩ r' b).ours (resume t b) l' vs x o s)
      (during : Called.Keeps child g) (after : Own.Keeps rest g') : Own.Keeps (.call (p := p) act child rest) (g ++ g')

inductive Called.Keeps : ∀ {r : Ours} {j : State} {f : Frame} {l : List Deed} {b : Outcome} {s : Ours},
    Called cs asked r j f l b s → List Lasted → Prop
  | ours {r s j f l vs x b C g} (mem code) (run : Own cs asked j r (start j f) l vs x b s) (during : Own.Keeps run g) :
      Called.Keeps (.ours (C := C) mem code run) (lasts b (Visit.outer a ⟨C,j,r,f,vs,x,b⟩ g))
  | others {r j l w b g} {f : Frame} (out) (steps : Steps cs asked f.readOnly ⟨j,r⟩ l w) (post gas size) (during : Steps.Keeps steps g) :
      Called.Keeps (.others (a := b) out steps post gas size) (lasts b g)

inductive Steps.Keeps : ∀ {static : Bool} {w : Chain} {l : List Deed} {v : Chain}, Steps cs asked static w l v → List Lasted → Prop
  | done {static} (w : Chain) : Steps.Keeps (.done (static := static) w) []
  | drift {static l k g} {w v : Chain} (step : Drift static w k) (rest : Steps cs asked static ⟨k,w.ours⟩ l v)
      (after : Steps.Keeps rest g) : Steps.Keeps (.drift step rest) g
  | enter {static k C f l l' b s g g'} {w v : Chain} (step : Enters static w C f k) (call : Called cs asked w.ours k f l b s)
      (rest : Steps cs asked static (settle w s b) l' v) (during : Called.Keeps call g) (after : Steps.Keeps rest g') :
      Steps.Keeps (.enter step call rest) (g ++ g')
  | create {static l g} {w v : Chain} {C : Child} {o : Order} (step : Starts cs static w C o)
      (asks : ∀ b ∈ (birthGame o (C.package.initcode C.init o)).asked H, b ∈ asked)
      (rest : Steps cs asked static (founded o C w.ours (birth o (C.package.initcode C.init o))) l v) (after : Steps.Keeps rest g) :
      Steps.Keeps (.create step asks rest) (Deed.created a (.birth C o (birth o (C.package.initcode C.init o))) ++ g)
  /-- Nothing of `lost` is kept. -/
  | undone {static l l' g} {w v u : Chain} (lost : Steps cs asked static w l u) (rest : Steps cs asked static w l' v)
      (after : Steps.Keeps rest g) : Steps.Keeps (.undone lost rest) g

end

/-- The creation of the contract at the address `a` and its calls, in their order, without what was undone. -/
inductive History.Keeps : ∀ {w : Chain} {l : List Deed} {v : Chain}, History cs asked w l v → List Lasted → Prop
  | done (w : Chain) : History.Keeps (.done w) []
  | next {l l' k g g'} {w v u : Chain} (opens : Opens cs w k) (steps : Steps cs asked false ⟨k,w.ours⟩ l v) (rest : History cs asked v l' u)
      (during : Steps.Keeps a steps g) (after : History.Keeps rest g') : History.Keeps (.next opens steps rest) (g ++ g')

variable {w v : Chain} {l : List Deed}

theorem Steps.keeps {static : Bool} (h : Steps cs asked static w l v) : ∃ g, h.Keeps a g := by
  refine Steps.rec (motive_1 := fun _ _ _ _ _ _ _ _ h => ∃ g, h.Keeps a g) (motive_2 := fun _ _ _ _ _ _ h => ∃ g, h.Keeps a g)
    (motive_3 := fun _ _ _ _ h => ∃ g, h.Keeps a g) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h
  · exact fun act => ⟨_,.halt act⟩
  · exact fun act b => ⟨_,.lost act b⟩
  · exact fun act asks rest ⟨_,h⟩ => ⟨_,.next act asks rest h⟩
  · exact fun ours act asks rest ⟨_,h⟩ => ⟨_,.adopt ours act asks rest h⟩
  · exact fun act child rest ⟨_,h⟩ ⟨_,h'⟩ => ⟨_,.call act child rest h h'⟩
  · exact fun mem code run ⟨_,h⟩ => ⟨_,.ours mem code run h⟩
  · exact fun out steps post gas size ⟨_,h⟩ => ⟨_,.others out steps post gas size h⟩
  · exact fun w => ⟨_,.done w⟩
  · exact fun step rest ⟨_,h⟩ => ⟨_,.drift step rest h⟩
  · exact fun step call rest ⟨_,h⟩ ⟨_,h'⟩ => ⟨_,.enter step call rest h h'⟩
  · exact fun step asks rest ⟨_,h⟩ => ⟨_,.create step asks rest h⟩
  · exact fun lost rest _ ⟨_,h⟩ => ⟨_,.undone lost rest h⟩

theorem History.keeps (h : History cs asked w l v) : ∃ g, h.Keeps a g := by
  induction h with
  | done w => exact ⟨_,.done w⟩
  | next opens steps rest ih =>
    obtain ⟨_,x⟩ := steps.keeps a
    obtain ⟨_,y⟩ := ih
    exact ⟨_,.next opens steps rest x y⟩

end
end Hence.Core.Open
