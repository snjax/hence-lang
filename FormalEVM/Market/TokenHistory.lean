import FormalEVM.Market.TotalHistory
import FormalEVM.IR.Auto.TokenPeers
import FormalEVM.IR.Auto.TokenSeed

/-! Certify a service deployment and its named ERC-20 dependencies together.
    Caller-supplied dependencies are already installed. Check that their
    observed storage represents the declared reachable state on all live
    keys. The certificate says nothing about unrelated slots or past blocks. -/
namespace FormalEVM.Market.Replay
open IR IR.Auto IR.Auto.ServiceReplay DSL.Exchange.Full World World.Execution
attribute [local irreducible] ServiceReplay.collect TokenPeers.check EVM.Create.address
  Proof.Account.publish DSL.Service.parse
set_option maxHeartbeats 600000

def Batch.starting (b : Batch) (body : EVM.Bytes) :=
  Proof.Account.publish b.before b.owner body (EVM.Deployment.initial b.owner.val b.access)

def acceptsToken (owner : Address) (j : State) (qs : List RecordedCall) (t : TokenSeed.Seed) :=
  match t.initial with
  | none => false
  | some s => decide (owner ≠ t.address) && TokenPeers.check t.address t.creator t.extra s j qs

/-- A single bounded run produces the evidence used for both the primary
    service preflight and the dynamic call footprints of all listed peers. -/
def replayTokens (lp exchange actions : List Nat) (body : EVM.Bytes)
    (base total : Nat) (b : Batch) (fuel : Nat) (tokens : List TokenSeed.Seed) : Bool :=
  match DSL.Service.parse actions (dependencies lp exchange) with
  | .error _ => false
  | .ok _ =>
    decide (b.nonce < 2^64 - 1 ∧ Calls.precompile b.owner = false ∧ Proof.Account.vacant b.before b.owner ∧
      max base total + EVM.Deployment.accessFee b.access ≤ b.gas) &&
    keysOk b.frames && !tokens.isEmpty &&
    match ServiceReplay.collect b.owner fuel (admitsFrame b.frames) (b.starting body) b.inputs with
    | none => false
    | some (qs,_) => tokens.all (acceptsToken b.owner (b.starting body) qs)

def TokenHistory (lp exchange actions : List Nat) (boot body : EVM.Bytes) (base total : Nat)
    (b : Batch) (tokens : List TokenSeed.Seed) : Prop :=
  Replayed lp exchange actions boot body base total b ∧ tokens ≠ [] ∧
    ∃ qs k, driveJournal (b.starting body) b.inputs = some (qs,k) ∧
      ∀ t ∈ tokens, ∃ s, t.initial = some s ∧ b.owner ≠ t.address ∧
        TokenPeers.Certified t.address t.creator t.extra s (b.starting body) qs k

theorem Checked.replayTokens {lp exchange actions raw boot body base total w b fuel tokens}
    (h : Checked raw boot body base total w) (sources : Sources lp exchange actions raw)
    (test : Replay.replayTokens lp exchange actions body base total b fuel tokens = true) :
    TokenHistory lp exchange actions boot body base total b tokens := by
  unfold Replay.replayTokens at test
  split at test
  · contradiction
  next p parsed =>
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at test
    obtain ⟨⟨⟨opening,keys⟩,nonempty⟩,pass⟩ := test
    split at pass
    · contradiction
    next qs k collected =>
      obtain ⟨played,preflight,owners⟩ := collect.sound (w.closedInput p) collected
      refine ⟨h.replay (fuel := fuel) sources ?_,?_,qs,k,played,?_⟩
      · rw [Witness.replay,parsed]
        exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨opening,keys⟩,preflight⟩
      · intro empty
        rw [empty] at nonempty
        contradiction
      · intro t mem
        have checked := List.all_eq_true.mp pass t mem
        unfold acceptsToken at checked
        split at checked
        · contradiction
        next s init =>
          obtain ⟨away,ok⟩ := Bool.and_eq_true_iff.mp checked
          have outside := of_decide_eq_true away
          exact ⟨s,init,outside,TokenPeers.check.sound (TokenSeed.Seed.reachable init)
            played (fun q hq => (owners q hq).symm ▸ outside) ok⟩

end FormalEVM.Market.Replay
