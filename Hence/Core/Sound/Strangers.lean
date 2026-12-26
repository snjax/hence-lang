import Hence.Core.Sound.Open

/-!
Nobody else calls with the address of one of our contracts. `Open.Enters` allows any sender, so a history alone does not exclude it. On a chain it
cannot happen: a transaction whose sender has code is not valid (EIP-3607), and the code of somebody else calls with its own address. `Apart` says
this about a history, with one line for each rule of `Own`, `Called` and `Steps`.

This is about the contracts in `Chain.ours`, not about everything that runs the same code. The owner of an ordinary account can let it delegate to the
runtime of a contract (EIP-7702). Then the code runs with the address of the account, and the owner can still send transactions, even to the account
itself. Such an account never comes into `ours`: it would need a creation that installs our runtime there. Its own code begins with 0xef, and no creation
installs such code (`EVM.validCode`). So `Apart` asks nothing of its transactions, and no theorem speaks about its state. If a history ever begins with
contracts that exist already, they must have the code of the package itself, which must not begin with 0xef.
-/
namespace Hence.Core.Open
open EVM (Bytes Hash modulus)
open World hiding Bytes
open World.Calls World.Execution Storage Sound

/-- None of our contracts stands at this address. -/
def Stranger (w : Chain) (a : Address) : Prop := ∀ D, (a,D) ∉ w.ours

section
variable [H : Hash] {cs : List Child} {asked : List Bytes}
mutual

/-- One line for each rule of `Own`, `Called` and `Steps`. Only `Steps.Apart.enter` and `.create` ask for something. A call that one of our contracts makes
    is `Own.call`, and there its own address is the right one. -/
inductive Own.Apart : ∀ {i : State} {r : Ours} {p : Process} {l : List Deed} {vs : List Talk} {x : Bool} {b : Outcome} {s : Ours},
    Own cs asked i r p l vs x b s → Prop
  | halt {i r p e left} (act : LocalCreate.step p = .halt e left) : Own.Apart (.halt (entry := i) (r := r) act)
  | lost {i r s p} (act : Lost r p) (b : Outcome) : Own.Apart (.lost (entry := i) (s := s) act b)
  | next {i r s p q l vs x b} (act asks) (rest : Own cs asked i r q l vs x b s) (then_ : Own.Apart rest) : Own.Apart (.next (p := p) act asks rest)
  | adopt {i r s p q l vs x b C data value} (ours : Adopts cs p q C data value) (act asks)
      (rest : Own cs asked i (if raised p q = .failed then r else ((Talk.mk p (.created q)).fresh,C) :: r) q l vs x b s)
      (then_ : Own.Apart rest) : Own.Apart (.adopt ours act asks rest)
  | call {i r r' s p t b o l l' vs x} (act) (child : Called cs asked r t.entry t.child l b r')
      (rest : Own cs asked i (settle ⟨t.entry,r⟩ r' b).ours (resume t b) l' vs x o s)
      (during : Called.Apart child) (then_ : Own.Apart rest) : Own.Apart (.call (p := p) act child rest)

inductive Called.Apart : ∀ {r : Ours} {j : State} {f : Frame} {l : List Deed} {b : Outcome} {s : Ours}, Called cs asked r j f l b s → Prop
  | ours {r s j f l vs x b C} (mem code) (run : Own cs asked j r (start j f) l vs x b s) (during : Own.Apart run) :
      Called.Apart (.ours (C := C) mem code run)
  | others {r j l w b} {f : Frame} (out) (steps : Steps cs asked f.readOnly ⟨j,r⟩ l w) (post gas size) (during : Steps.Apart steps) :
      Called.Apart (.others (a := b) out steps post gas size)

inductive Steps.Apart : ∀ {static : Bool} {w : Chain} {l : List Deed} {v : Chain}, Steps cs asked static w l v → Prop
  | done {static} (w : Chain) : Steps.Apart (.done (static := static) w)
  | drift {static l k} {w v : Chain} (step : Drift static w k) (rest : Steps cs asked static ⟨k,w.ours⟩ l v) (then_ : Steps.Apart rest) :
      Steps.Apart (.drift step rest)
  | enter {static k C f l l' b s} {w v : Chain} (step : Enters static w C f k) (call : Called cs asked w.ours k f l b s)
      (rest : Steps cs asked static (settle w s b) l' v) (stranger : Stranger w f.sender) (during : Called.Apart call) (then_ : Steps.Apart rest) :
      Steps.Apart (.enter step call rest)
  | create {static l} {w v : Chain} {C : Child} {o : Order} (step : Starts cs static w C o)
      (asks : ∀ b ∈ (birthGame o (C.package.initcode C.init o)).asked H, b ∈ asked)
      (stranger : Stranger w o.sender)
      (rest : Steps cs asked static (founded o C w.ours (birth o (C.package.initcode C.init o))) l v) (then_ : Steps.Apart rest) :
      Steps.Apart (.create step asks rest)
  /-- What was undone is not looked at. -/
  | undone {static l l'} {w v u : Chain} (lost : Steps cs asked static w l u) (rest : Steps cs asked static w l' v) (then_ : Steps.Apart rest) :
      Steps.Apart (.undone lost rest)

end

end
end Hence.Core.Open

