import Hence.Core.Sound.History
import Hence.Core.Sound.Time
import Hence.Core.Sound.Lasting

/-! Properties that need increasing block times, in the open world.

`Guarantee` holds for block times in any order. A property such as "the last
change is not in the future" needs more. It is proved from the specifications
alone, with `Package.Starts` and `Package.Lasting`, and then holds in every
history whose block times never decrease. -/
namespace Hence.Core.Open
open EVM (Bytes Hash modulus)
open World hiding Bytes
open World.Calls World.Execution Storage Sound

/-- One property for each contract of a family. -/
abbrev Property := Child → Spec.State → Nat → Prop

/-- It holds in the states that the specifications reach, if time goes forward. -/
structure Property.Lasts (I : Property) (cs : List Child) : Prop where
  starts : ∀ C ∈ cs, C.package.Starts (I C)
  lasts : ∀ C ∈ cs, C.package.Lasting (I C)
  /-- A contract without a lock can be entered during its own calls, so the property has to hold there too. -/
  during : ∀ C ∈ cs, C.package.guard = none → ∀ {me now s t c i}, Genuine me now c → I C s now →
    C.package.AtCall me now (C.package.turn none s c i) t → I C t now

/-- A history whose block times never decrease. -/
inductive Forward [H : Hash] (cs : List Child) (asked : List Bytes) : Chain → List Deed → Chain → Prop
  | done (w : Chain) : Forward cs asked w [] w
  | next {w v u : Chain} {k : State} {l l' : List Deed} (opens : Opens cs w k)
      (later : blockTime w.state ≤ blockTime k) (steps : Steps cs asked false ⟨k,w.ours⟩ l v)
      (rest : Forward cs asked v l' u) : Forward cs asked w (l ++ l') u

/-- Every contract that rests when a visit begins has the property at that time. -/
def Deed.Has [Hash] (I : Property) (asked : List Bytes) : Deed → Prop
  | .visit v => ∃ φ, v.contract.package.At asked (prior v.frame.owner v.world v.frame) φ ∧
      ∀ s, φ = .idle s → Reached v.contract.package v.frame.owner s ∧ I v.contract s (blockTime v.world)
  | _ => True

variable {I : Property} {cs : List Child}

/-- The property as something to know about resting contracts. -/
def Property.lore (I : Property) (cs : List Child) (lasts : I.Lasts cs) (G : Group) : Lore where
  cs := cs
  In := G
  From := .none
  fair _ _ _ h := nomatch h
  Holds C a now s := C ∈ cs ∧ Reached C.package a s ∧ I C s now
  Ages now next := now ≤ next
  reached h := h.2.1
  born known real args flow _ := ⟨known,.born real args flow,lasts.starts _ known real args flow⟩
  later known h moves := ⟨known,.later h.2.1 moves,(lasts.lasts _ known).moves moves h.2.2⟩
  during known h free real shown := ⟨known,.during h.2.1 free real shown,lasts.during _ known free real h.2.2 shown⟩
  ages h more := ⟨h.1,h.2.1,(lasts.lasts _ h.1).ages h.2.2 more⟩

section
variable [H : Hash] {asked : List Bytes} {w v : Chain} {l : List Deed} {j : State}

theorem Forward.history (past : Forward cs asked w l v) : History cs asked w l v := by
  induction past with
  | done w => exact .done w
  | next opens _ steps _ ih => exact .next opens steps ih

theorem Forward.chronicle (lasts : I.Lasts cs) (past : Forward cs asked w l v) (G : Group) :
    Chronicle (I.lore cs lasts G) asked w l v := by
  induction past with
  | done w => exact .done w
  | next opens later steps _ ih => exact .next opens later steps ih

/-- **No transaction is sent from the address of one of our contracts**, and no code of others runs for such an address. -/
inductive Forward.Apart : ∀ {w : Chain} {l : List Deed} {v : Chain}, Forward cs asked w l v → Prop
  | done (w : Chain) : Forward.Apart (.done w)
  | next {l l' k} {w v u : Chain} (opens : Opens cs w k) (later : blockTime w.state ≤ blockTime k) (steps : Steps cs asked false ⟨k,w.ours⟩ l v)
      (rest : Forward cs asked v l' u) (during : Steps.Apart steps) (then_ : Forward.Apart rest) : Forward.Apart (.next opens later steps rest)

/-- The creation of the contract at the address `a` and its calls, in their order, without what was undone. -/
inductive Forward.Keeps (a : Address) : ∀ {w : Chain} {l : List Deed} {v : Chain}, Forward cs asked w l v → List Lasted → Prop
  | done (w : Chain) : Forward.Keeps a (.done w) []
  | next {l l' k g g'} {w v u : Chain} (opens : Opens cs w k) (later : blockTime w.state ≤ blockTime k)
      (steps : Steps cs asked false ⟨k,w.ours⟩ l v) (rest : Forward cs asked v l' u)
      (during : Steps.Keeps a steps g) (after : Forward.Keeps a rest g') : Forward.Keeps a (.next opens later steps rest) (g ++ g')

/-- Every such history has a list of what has lasted. -/
theorem Forward.keeps {a : Address} {past : Forward cs asked w l v} (h : past.Apart) : ∃ g, past.Keeps a g := by
  induction h with
  | done w => exact ⟨_,.done w⟩
  | next opens later steps rest during _ ih =>
    obtain ⟨g,h⟩ := during.keeps (a := a)
    obtain ⟨g',h'⟩ := ih
    exact ⟨_,.next opens later steps rest h h'⟩

/-- The property holds whenever a contract of a closed group is entered while it rests,
    and at the end. -/
theorem Certificate.lasting (cert : Certificate cs) (lasts : I.Lasts cs)
    (past : Forward cs asked ⟨j,[]⟩ l w) (safe : ¬ Collides H (risk cs) asked) {G : Group} (closed : Closed asked l G) :
    (∀ v, .visit v ∈ l → G v.frame.owner v.contract → (Deed.visit v).Has I asked) ∧
    ∀ a C, (a,C) ∈ w.ours → G a C → ∃ s, Reached C.package a s ∧ I C s (blockTime w.state) ∧
      C.package.At asked (account a w.state) (.idle s) := by
  have ⟨met,_,rested,_⟩ := (past.chronicle lasts G.wide).explained (K := I.lore cs lasts G.wide) cert
    (cert.loose rfl rfl) safe (.none j fun _ _ => rfl) closed.wide
  refine ⟨fun v m g => ?_,fun a C m g => ?_⟩
  · obtain ⟨φ,at_,holds⟩ := (met _ m (.inl g)).held
    exact ⟨φ,at_,fun s e => (holds s e).2⟩
  · have ⟨s,⟨_,past,has⟩,at_⟩ := rested.each a C m (.inl g)
    exact ⟨s,past,has,at_⟩

end
end Hence.Core.Open
