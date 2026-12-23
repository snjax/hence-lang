import Hence.ThreePool.MoveShares

namespace Hence.Tests.MoveShares
open IR.Auto IR.Auto.Batch IR.Auto.Batch.Timed.Calls Timed.Calls.MoveForecast
open DSL.ThreePool DSL.Fixed ThreePool.MoveForecast
open ThreePool.ReadGas.Shares (peer)

private def chain : List Request → List Nat → Flow (Result Unit)
  | [], vs => .done ⟨(),vs.reverse,[]⟩
  | q::qs, vs => .call q fun
    | .returned [n] => chain qs (n::vs)
    | _ => .fail

-- Any list of well-typed LP calls is covered, even if the token refuses a write.
example {mix : Mixed peer} (dom : Domain mix) (owner : World.Address)
    (s : Snapshot mix shares) (qs : List Request) (vs : List Nat)
    (inputs : ∀ q ∈ qs, q.target = mix.asset.val ∧ q.method ∈ peer.headers ∧
      q.method.accepts q.args = true) :
    ∃ p, predict dom true owner s (checked (chain qs vs)) = some p ∧ (result p.out).isSome = true := by
  apply predict_total
  induction qs generalizing vs with
  | nil => rfl
  | cons q qs ih =>
    obtain ⟨addr,called,args⟩ := inputs q (by simp)
    exact ⟨shares_available addr called args,fun n _ =>
      ih (n::vs) fun a h => inputs a (List.mem_cons_of_mem q h)⟩

private def live : LP.Scope := fun _ _ => False
private def start : Snapshot (roles live 30 [] []) shares where
  ledger := DSL.CurveLP.initial 25 [] [] 2 7
  valid := DSL.CurveLP.Valid.initial (by decide) (by decide) (by decide) (by decide) (by decide)
  book := fun _ => DSL.empty
  live := by rintro _ ⟨_,mem,_⟩; contradiction

private def supply := Tokens.Op.supply.request 30
private def mint := (Tokens.Op.mint 26 7).request 30
private def burn (n : Nat) := (Tokens.Op.burn 26 n).request 30
private def run (qs : List Request) : Option (Bool × List Nat × Nat) := do
  let dom ← domain live 30 [] []
  let p ← predict dom true 25 start (checked (chain qs []))
  let r ← result p.out
  let vs := match r with
    | .done x => x.values
    | .denied _ => []
  return (r.success,vs,DSL.LP.supply p.closing.ledger)

#guard run [supply,mint,supply,burn 7,supply] == some (true,[700,1,707,1,700],700)
-- The burn exceeds the new balance. Revert the earlier mint as well.
#guard run [mint,burn 8] == some (false,[],700)
#guard (run [{mint with args := [2^160,7]}]).isNone
#guard (run [burn (2^256)]).isNone
#guard (run [{supply with target := 31}]).isNone
#guard (run [{mint with method := Assets.transfer}]).isNone

#print axioms Hence.ThreePool.MoveForecast.shares_available
end Hence.Tests.MoveShares
