import Hence.IR.Auto.Batch.MoveForecast
import Hence.ThreePool.MoveFrames
import Hence.DSL.ThreePool.Tokens

/-! Instantiate the certified flow interpreter with the same share-token
profile and journal domain as the six transfer-bearing ThreePool rows. -/
namespace Hence.ThreePool.MoveForecast
open IR.Auto IR.Auto.Batch IR.Auto.Batch.Timed.Calls
open Timed.Calls.MoveForecast ProjectReplay JournalReplay Participants
open ReadGas.Shares (peer)
open DSL.ThreePool

def shares : Oracle peer where
  valid := DSL.CurveLP.Valid
  step owner s req v :=
    match eq : Tokens.decode req with
    | none => none
    | some op =>
      some ⟨op.result s owner.val, op.preserves v owner.val,
        fun x ok => (Tokens.admitted (o:=x.1) (t:=x.2) v owner.isLt eq).mp ok⟩

def roles (live : LP.Scope) (token : World.Address) (books : List Book) (who : List Nat) :=
  LiquidityGas.roles live token (coins books) (coinKeys who)

/-- Validate key separation once for all predicted paths. Each operation
still checks that its address and all relevant keys are in this domain. -/
def domain (live : LP.Scope) (token : World.Address) (books : List Book) (who : List Nat) :
    Option (Domain (roles live token books who)) :=
  if ok : TokenPeers.separate (AddressBook.cells who) = true then
    some ⟨fun t => by change Decidable (∃ b ∈ books, t = b.token);infer_instance,
          fun _ k => by change Decidable (k ∈ AddressBook.cells who);infer_instance,
          fun _ _ h => Token.separated_sound (TokenPeers.separate.sound ok) h⟩
  else none

def snapshot {mix : Mixed peer} {owner : World.Address} {k : World.Execution.State}
    {book : Books} {ledger : DSL.State} (h : mix.Ready owner k book ledger) :
    Snapshot mix shares :=
  ⟨book,ledger,fun t mem => (h.coins t mem).2.2.2.1,h.rep.1⟩

end Hence.ThreePool.MoveForecast
