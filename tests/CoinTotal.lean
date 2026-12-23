import Hence.IR.Auto.Batch.CoinTotal

namespace Hence.Tests.CoinTotal
open DSL.Fixed IR.Auto.Batch Timed.Calls Timed.Calls.ReadForecast
open JournalReplay.Participants (coinKeys)

def methods := [TokenPeer.interface .balanceOf, TokenPeer.interface .allowance,
  TokenPeer.interface .totalSupply, TokenPeer.interface .transferFrom]

-- A caller can supply a mixed catalog and reuse a participant book at any state.
example {σ : Type} (book : Books) (who : List Nat) (peers : Peers)
    (listed : ∀ t, Decidable (peers t)) (tracked : ∀ t k, Decidable (coinKeys who t k))
    (q : Request) (bound : q.target < 2^160) (member : peers ⟨q.target,bound⟩)
    (called : q.method ∈ methods) (args : q.args ⊆ who)
    (valid : q.method.accepts q.args = true) (v : q.method.view = true) :
    ∃ a, (coins (σ:=σ) methods peers (coinKeys who) book listed tracked).read q v = some a :=
  coins_total (TokenPeer.effects (by decide +kernel))
    (.ofParticipants bound member called valid args) v

def last := 2^160 - 1
def peers : Peers := fun t => t.val ∈ [11,12,13]
def keys : Keys := fun t k =>
  (t.val,k) ∈ [(11,Token.Cell.balance last), (12,Token.Cell.allowance 7 8),
    (11,Token.Cell.balance (2^160))]
def reader := coins (σ:=Unit) methods peers keys (fun t _ => t.val)
  (fun _ => by unfold peers; infer_instance) (fun _ _ => by unfold keys; infer_instance)

def chain : List Request → Flow (Result Unit)
  | [] => .done {state := ()}
  | q :: qs => .call q fun
      | .returned [n] => do
        let r ← chain qs
        return {r with values := n :: r.values}
      | _ => .fail

def run (qs : List Request) : Option (List Nat) := do
  let p ← predict reader (qs.map (·.method)) (chain qs)
  let .done r := p.out | none
  return r.values

def balance : Request := ⟨11,TokenPeer.interface .balanceOf,[last]⟩
def allowance : Request := ⟨12,TokenPeer.interface .allowance,[7,8]⟩
def supply : Request := ⟨13,TokenPeer.interface .totalSupply,[]⟩

#guard run [balance] == some [11]
#guard run [balance,allowance,supply] == some [11,12,DSL.Examples.Token.supply]
-- The provider checks coverage separately for each target and ordered pair.
#guard (run [{balance with target := 12}]).isNone
#guard (run [balance,{allowance with args := [8,7]},supply]).isNone
#guard (run [{supply with target := 14}]).isNone
#guard (run [{supply with target := 2^160 + 13}]).isNone
-- Tracking a key cannot override a non-canonical ABI word.
#guard (run [{balance with args := [2^160]}]).isNone
#guard (run [⟨13,TokenPeer.interface .decimals,[]⟩]).isNone
#guard (run [{supply with args := [0]}]).isNone
#guard (run [⟨11,TokenPeer.interface .transferFrom,[7,8,1]⟩]).isNone

end Hence.Tests.CoinTotal
