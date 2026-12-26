import Hence.World.CodeLocal
import Hence.Core.Sound.Open
import Hence.Core.Sound.Blank
import Hence.Core.Exec.Needs

/-! A library is a contract without state whose methods only compute. Another contract keeps its shared mathematics
there. The code of a method is right only for arguments within bounds that it does not test, so the statement about its
bytes is conditional. Whoever asks the library has to show the bounds at each call.

`Library` is about any account with these bytes. It does not matter who created it and how. The statement names nothing
of the prover: `Exec/Library.lean` proves it. -/
namespace Hence.Core
open World World.Execution
open EVM (Hash)
open World.Calls (precompile)

/-- No call, no CREATE, no hash and no storage. -/
def mute (op : Nat) : Bool := Coverage.localOpcode op && op != 0x20 && !Sound.stores op

/-- Computed: the package is a library. It has no state, no assumption and no instruction that calls,
not even one that is never reached. -/
def Package.computes (P : Package) : Bool :=
  P.spec.decoding == {} && Coverage.scan mute 0 P.runtime && P.spec.tables.isEmpty && P.spec.invariants.isEmpty && P.layout.entries.isEmpty &&
  P.guard.isNone && P.clock.isNone && P.peers.isEmpty && P.laws.isEmpty && P.libraries.isEmpty && P.holes.isEmpty &&
  P.spec.owes.isNone && P.spec.methods.all (·.view) &&
  P.spec.receive.isNone && P.spec.creation.inputs.isEmpty && P.spec.creation.outputs.isEmpty &&
  P.layout.named.isEmpty && match P.spec.creation.body with | .stop => true | _ => false

/-- Every call of an account with these bytes ends as the source says, if its arguments are what `N` expects: with the
result, for a reason that the source gives, for lack of gas, or because a static call may not write. A call that succeeds
has used at most the stated gas. The state is empty before each call, since a library has none. -/
def Package.RightFor (P : Package) (N : Exec.Needs) : Prop :=
  ∀ [H : Hash] {asked : List EVM.Bytes} {me : Address} {j : State} {f : World.Frame},
    j.ledger.code me = P.runtime → Sound.Own me f → precompile me = false → Sound.Sane j f → f.value ≤ j.ledger.balance me →
    Open.Sized j → ¬ Storage.Collides H P.layout.risk asked → N.Hold P.spec f.data →
    ∃ a ψ, run j f = some a ∧ P.Acts asked j f (.idle (Spec.State.empty.update [])) [] a ψ ∧
      (a.exit.success = true → f.gas ≤ a.gasLeft + P.claim f.data)

/-- The certificate of a library. The source says what its methods compute, and `N` for which arguments. -/
structure Library (source : String) (P : Package) (N : Exec.Needs) : Prop where
  source : Spec.parse source = .ok P.spec
  computes : P.computes = true
  answers : P.RightFor N

end Hence.Core
