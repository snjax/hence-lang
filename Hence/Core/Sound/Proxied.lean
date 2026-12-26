import Hence.World.CodeLive
import Hence.Core.Sound.Proxy
import Hence.Core.Sound.Upgrades

/-! A contract whose code only hands its calls to other code.

The account has the bytes of a proxy, and the specification is about the bytes at another address. `Front.checks` proves
from the bytes of the proxy that it passes every call on, and the checker proves the other code as if the account had it
itself. Here both are put together: what a caller of the account gets, and what happens to its storage.

The proxy finds the address of the other code in its own bytes, or in a field of the specification. If a call changes this
field, somebody else's code runs from then on, and nothing is said about it. The specification says who can do that.

That the other account has the code is a premise. It has to be so after the creation, and may not change later. -/
namespace Hence.Core
open EVM (Bytes Hash modulus)
open World hiding Bytes
open World.Calls World.Execution Storage Sound

structure Proxied where
  /-- The specification, with the bytes that the other account has. -/
  code : Package
  /-- The bytes of the account itself. -/
  proxy : Bytes
  front : Front
  /-- The field that has the address of the other code. Without meaning if the address is a part of `proxy`. -/
  field : String := ""

namespace Proxied

/-- Where the contract stands. -/
inductive Stage where
  | here (s : Spec.State)
  /-- A call has named another account, and left this state. -/
  | left (s : Spec.State)

variable (B : Proxied)

/-- As it is created. -/
def whole : Package := {B.code with runtime := B.proxy}

/-- The account whose code runs in this state. -/
def runs (s : Spec.State) : Address := match B.front.site with
  | .code a => Fin.ofNat _ a
  | .slot _ => Fin.ofNat _ (s B.field [])

/-- The same account, found in the storage. -/
def named (me : Address) (j : State) : Address := B.front.site.at (j.ledger.state.current me)

/-- This account has the code that the specification is about. -/
def There (j : State) (x : Address) : Prop := j.ledger.code x = B.code.runtime ∧ precompile x = false

def At [Hash] (asked : List Bytes) (me : Address) (j : State) : Stage → Prop
  | .here s => j.ledger.code me = B.proxy ∧ B.code.Ticks (blockTime j) ∧ B.There j (B.runs s) ∧
      B.code.At asked (account me (install me B.code.runtime j)) (.idle s)
  | .left _ => j.ledger.code me = B.proxy

/-- How the stage changes in one entry. -/
inductive Later (me : Address) (now : Nat) : Stage → Stage → Prop
  | here {s t : Spec.State} (moves : B.code.Moves me now none s t) : Later me now (.here s) (.here t)
  | leave {s t : Spec.State} (moves : B.code.Moves me now none s t) (other : B.runs t ≠ B.runs s) : Later me now (.here s) (.left t)
  | left (s : Spec.State) : Later me now (.left s) (.left s)

/-- Everything that a call into the contract can do. -/
inductive Does [Hash] (asked : List Bytes) (j : State) (f : Frame) (a : Outcome) : Stage → Stage → Prop
  | here {s t : Spec.State} (passes : B.code.Passes B.front.toToll asked j f s a t) (same : B.runs t = B.runs s) :
      Does asked j f a (.here s) (.here t)
  /-- Also this call does what the specification says. It is the last one. -/
  | leave {s t : Spec.State} (passes : B.code.Passes B.front.toToll asked j f s a t) (other : B.runs t ≠ B.runs s) :
      Does asked j f a (.here s) (.left t)
  | left (s : Spec.State) : Does asked j f a (.left s) (.left s)

/-- Our code always comes to an end. -/
def Waits (_ : State) (_ : Frame) : Stage → Prop
  | .here _ => False
  | .left _ => True

def course (_ : Hash) (asked : List Bytes) (me : Address) : Course Stage where
  At := B.At asked me
  Later := B.Later me
  Does := B.Does asked
  Waits := Waits

/-- The other account keeps the code. By `Guarantee.stays` this code cannot remove or replace itself. An account can still
    disappear at the end of the transaction that created it, if its creation code has executed SELFDESTRUCT (EIP-6780). -/
def Keeps (me : Address) (j k : State) : Prop := Lasts B.code.runtime (B.named me j) j k

/-- The field has the slot that the proxy reads, and this slot for itself. -/
def holds : Bool := match B.front.site with
  | .code _ => true
  | .slot k => (B.code.places.lookup B.field).any fun (p : Place) => match B.code.layout.entries[p.entry]? with
    | some (Entry.scalar slots) => slots[p.field]? == some k && B.code.among p.entry p.field == [(B.field,{entry := p.entry, field := p.field})]
    | _ => false

/-- Nothing that the code can reach removes an account, creates one or runs foreign code. What stands behind the last instruction, such
    as the data of a compiler, does not count: `alive` begins again at each place where a jump can land. -/
def stays : Bool := Coverage.alive Coverage.localOpcode 0 true B.code.runtime

/-- What the checker has proved. All but `runtime` is computed. -/
structure Checked : Prop where
  passes : B.front.checks B.proxy = true
  holds : B.holds = true
  runtime : B.code.Runtime
  /-- The code calls nobody. -/
  alone : B.code.solitary = true
  free : B.code.guard = none
  filled : B.code.holes = []

/-- A transaction can pay for every call, also for the price of handing it on. -/
structure Affordable : Prop where
  methods : ∀ m ∈ B.code.spec.methods, m.outputs.all Abi.Slot.taken = true ∧ Package.callPrice m + B.code.passed B.front.toToll m ≤ B.code.block
  bare : 21000 + B.code.passedBare B.front.toToll ≤ B.code.block
  idle : 21000 + 16*4 + B.code.passedIdle B.front.toToll ≤ B.code.block

instance : Decidable B.Affordable :=
  decidable_of_iff ((∀ m ∈ B.code.spec.methods, m.outputs.all Abi.Slot.taken = true ∧
    Package.callPrice m + B.code.passed B.front.toToll m ≤ B.code.block) ∧ 21000 + B.code.passedBare B.front.toToll ≤ B.code.block ∧
    21000 + 16*4 + B.code.passedIdle B.front.toToll ≤ B.code.block)
    ⟨fun ⟨a,b,c⟩ => ⟨a,b,c⟩,fun ⟨a,b,c⟩ => ⟨a,b,c⟩⟩

/-- Everything that is proved about a contract behind a proxy. `init` creates the proxy. -/
structure Certificate (init : Bytes) (need : Nat) : Prop where
  checked : B.Checked
  creation : B.whole.Constructor init need
  affordable : B.whole.Affordable init need
  wire : Abi.static B.code.spec = true
  prices : B.Affordable
  stays : B.stays = true

/-- What it means. -/
structure Guarantee (init : Bytes) (need : Nat) : Prop where
  /-- If the account that the proxy names has the code when the proxy is created, and keeps it. -/
  lives : B.whole.Pledge init need B.course .here (fun me j => B.There j (B.named me j)) B.Keeps B.code.Ticks
  /-- No field is missing in the states that `lives` speaks about. -/
  determined : B.code.Determined
  /-- No storage changes but that of the entries that the specification changes. -/
  confined : B.code.Confined
  prices : B.Affordable
  /-- The code executes no SELFDESTRUCT, creates nothing and runs no other code. -/
  stays : B.stays = true

end Proxied

/-! ### Proof -/

namespace Sound
variable [H : Hash] {B : Proxied} {asked : List Bytes} {me : Address} {j : State} {f : Frame} {a : Outcome} {s : Spec.State}

/-- The proxy and the specification name the same account. -/
theorem _root_.Hence.Core.Proxied.Checked.names (h : B.Checked) {phys left : Nat → Nat}
    (rep : Storage.Represents B.code.layout asked phys (B.code.cells s) left) : B.front.site.at phys = B.runs s := by
  have holds := h.holds
  unfold Proxied.holds at holds
  unfold Proxied.runs
  cases site : B.front.site with
  | code a => rfl
  | slot k =>
    rw [site] at holds
    obtain ⟨p,_,holds⟩ := (Option.any_eq_true _ _).mp holds
    split at holds
    next slots entry =>
      obtain ⟨at_,place⟩ := Bool.and_eq_true_iff.mp holds
      have at_ := eq_of_beq at_
      have place := eq_of_beq place
      obtain ⟨low,here⟩ := List.getElem?_eq_some_iff.mp at_
      have valid : B.code.layout.Valid ⟨p.entry,[],p.field⟩ := ⟨_,entry,rfl,low⟩
      have free : B.code.layout.Asked asked ⟨p.entry,[],p.field⟩ := by
        intro b e
        unfold Storage.Layout.preimages at e
        rw [entry] at e
        contradiction
      have := rep.read valid free
      rw [← hold_spread,B.code.hold_alone (c := ⟨p.entry,[],p.field⟩) place rfl] at this
      unfold Storage.Layout.slot at this
      rw [entry] at this
      dsimp only at this
      rw [List.getElem?_eq_getElem low,here] at this
      exact congrArg (Fin.ofNat (2^160)) this
    · cases holds

/-- What a call of the account comes to. -/
theorem _root_.Hence.Core.Proxied.Checked.call (h : B.Checked) (own : Own me f) (native : precompile me = false) (sane : Sane j f)
    (funds : f.value ≤ j.ledger.balance me) (known : ∀ b ∈ hashed j (start j f), b ∈ asked)
    (safe : ¬ Collides H B.code.layout.risk asked) (at_ : B.At asked me j (.here s)) :
    ∃ a t, run j f = some a ∧ B.At asked me a.pending t ∧ B.Later me (blockTime j) (.here s) t ∧ B.Does asked j f a (.here s) t := by
  obtain ⟨code,tick,⟨there,native'⟩,at_⟩ := at_
  obtain ⟨K,same,all⟩ := B.front.passes h.passes own native code
  rw [show B.front.site.at (j.ledger.state.current me) = B.runs s from h.names at_.phase.2.1] at all
  generalize named : B.runs s = x at *
  have mine : (lentWorld K x).ledger = j.ledger := same.ledger
  -- The other code always answers.
  have answers {G : Nat}
      (asks : precompile x = false → ∀ h ∈ hashed (lentWorld K x) (start (lentWorld K x) (relayed f x f.data G)),h ∈ hashed j (start j f))
      (fine : Sane j f → Sane (lentWorld K x) (relayed f x f.data G)) :=
    guest (me := me) (j := lentWorld K x) (f := relayed f x f.data G) (sel := fun _ => True) h.alone (serves_all h.runtime) trivial own.1 rfl
      native native' (fine sane) (by rw [mine]; exact funds) (by rw [mine]; exact there)
      (by unfold blockTime at tick ⊢; rw [mine]; exact tick) (by rw [account_ledger mine]; exact at_)
      (fun b m => known b (asks native' b m)) safe
  rcases all with ⟨a,ran,relay⟩ | lost
  case inr =>
    obtain ⟨G,child,fine,asks⟩ := lost.child
    obtain ⟨_,_,ran,_⟩ := answers asks fine
    rw [child] at ran; cases ran
  have time : blockTime a.pending = blockTime j := ran_time ran
  refine ⟨a,?_⟩
  have stay (p : B.code.Passes B.front.toToll asked j f s a s) (back : a.pending = j) :
      ∃ t, run j f = some a ∧ B.At asked me a.pending t ∧ B.Later me (blockTime j) (.here s) t ∧ B.Does asked j f a (.here s) t :=
    ⟨.here s,ran,by rw [back]; exact ⟨code,tick,by rw [named]; exact ⟨there,native'⟩,at_⟩,.here (.refl _ _),.here p rfl⟩
  have answered {G : Nat} {b : Outcome} (paid : f.gas ≤ G + B.front.before.den f.data.length + 2600)
      (child : run (lentWorld K x) (relayed f x f.data G) = some b)
      (asks : ∀ h ∈ hashed (lentWorld K x) (start (lentWorld K x) (relayed f x f.data G)),h ∈ hashed j (start j f))
      (fine : Sane j f → Sane (lentWorld K x) (relayed f x f.data G))
      (ends : (a.exit = passed b.exit.success (returned K x b) (World.Calls.data b.exit) ∧
          a.pending = if a.exit.success then returned K x b else j) ∨
        (G/64 + b.gasLeft < B.front.after.den (World.Calls.data b.exit).length ∧ a.exit = .exception ∧ a.pending = j)) :
      ∃ t, run j f = some a ∧ B.At asked me a.pending t ∧ B.Later me (blockTime j) (.here s) t ∧ B.Does asked j f a (.here s) t := by
    obtain ⟨b',t,ran₂,_,_,meets,ready⟩ := answers (fun _ => asks) fine
    obtain rfl : b' = b := Option.some.inj (ran₂.symm.trans child)
    have codes := run_code child
    have here : (lentWorld K x).ledger.code me = B.proxy := by rw [mine]; exact code
    have meets := meets_real (f := {relayed f x f.data G with codeAt := me}) own.1 (j := lentWorld K x)
      (R := B.proxy) here ((congrFun codes me).trans here) meets
    rcases passes (T := B.front.toToll) (j := j) (K := K) own.1 same.ledger meets paid ends with ⟨p,back⟩ | ⟨p,back,ok⟩
    · exact stay p back
    · have world : a.pending.ledger = b'.pending.ledger := by rw [back]; unfold returned; rw [ok]; rfl
      have code' : a.pending.ledger.code me = B.proxy := by rw [run_code ran]; exact code
      by_cases to : B.runs t = B.runs s
      · refine ⟨.here t,ran,⟨code',by rw [time]; exact tick,?_,?_⟩,.here (passes_moves h.runtime.owes own.1 sane funds p),.here p to⟩
        · rw [to,named]; exact ⟨by rw [run_code ran]; exact there,native'⟩
        · rw [account_ledger world]; exact at_of_ready h.free h.runtime.owes ready
      · exact ⟨.left t,ran,code',.leave (passes_moves h.runtime.owes own.1 sane funds p) to,.leave p to⟩
  cases relay with
  | short low out =>
    refine stay (.short ?_ (by rw [out]; rfl) (by rw [out])) (by rw [out])
    unfold passNeed
    omega
  | deep full fail back => exact stay (.deep (same.depth ▸ full) fail back) back
  | called G b paid child asks fine _ exit left => exact answered paid child asks fine (.inl ⟨exit,left⟩)
  | late G b paid child asks fine _ low exit back => exact answered paid child asks fine (.inr ⟨low,exit,back⟩)

end Sound

theorem Proxied.Certificate.guarantee {B : Proxied} {init : Bytes} {need : Nat} (cert : B.Certificate init need) :
    B.Guarantee init need := by
  have h := cert.checked
  refine ⟨Package.pledge cert.creation cert.affordable cert.wire ?_ ?_ ?_,Package.determined h.runtime.complete,
    Package.confined h.runtime.complete,cert.prices,cert.stays⟩
  · intro H asked me safe native
    refine ⟨fun {j f a s} own sane funds known ran at_ => ?_,fun {j f s} own sane funds known at_ none_ => ?_⟩
    · cases s with
      | here s =>
        obtain ⟨a',t,ran',rest⟩ := h.call own native sane funds known safe at_
        obtain rfl : a' = a := Option.some.inj (ran'.symm.trans ran)
        exact ⟨t,rest⟩
      | left s => exact ⟨.left s,(congrFun (run_code ran) me).trans at_,.left s,.left s⟩
    · cases s with
      | here s =>
        exfalso
        obtain ⟨_,_,ran,_⟩ := h.call own native sane funds known safe at_
        rw [none_] at ran; cases ran
      | left => trivial
  · intro H asked me j s time there at_
    have ⟨code,at_⟩ := at_whole h.filled at_
    refine ⟨code,time,?_,at_⟩
    rw [← h.names at_.phase.2.1]; exact there
  · intro H asked me j k s at_ link
    cases s with
    | here s =>
      obtain ⟨code,_,⟨there,native⟩,at_⟩ := at_
      have keeps := link.link
      unfold Proxied.Keeps Proxied.named at keeps
      have same : B.front.site.at (j.ledger.state.current me) = B.runs s := h.names at_.phase.2.1
      rw [same] at keeps
      exact ⟨link.code.trans code,link.time,⟨keeps there,native⟩,at_next h.runtime.owes at_ link⟩
    | left => exact link.code.trans at_

end Hence.Core
