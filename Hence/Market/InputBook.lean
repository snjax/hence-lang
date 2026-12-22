import Hence.Market.NetworkDelivery

/-! Predict a participant set before executing the requests. The ABI lookup
    supplies candidates only. An omitted cell, including a cell touched only
    by a reverted callback, must still pass the independent frame check. -/
namespace Hence.Market.Replay.Book
open World World.Execution Proof IR.Auto IR.Auto.ServiceReplay

private def signatures := DSL.Exchange.Full.program.endpoints.map fun ep =>
  (EVM.methodID ep.canonical, ep.types)

/-- Include address arguments of the unique matching static ABI entry.
    Token balance and allowance operations share the LP interface. -/
def addressArgs (data : EVM.Bytes) : List Nat := Id.run do
  let tag := data.take 4
  if tag.length < 4 then return []
  let key := EVM.read 4 tag
  let [(_,types)] := signatures.filter (·.1 == key) | return []
  let words := ((data.drop 4).take (32 * types.length)).map UInt8.toNat
  let some args := DSL.Service.decode types words | return []
  return (types.zip args).filterMap fun (ty,v) => if ty == .address then some v else none

def fromAddresses (creator : Address) (targets : List Address) (xs : List Request) : List Nat :=
  (0 :: creator.val :: targets.map (·.val) ++ xs.flatMap fun i =>
    i.frame.sender.val :: addressArgs i.frame.data).eraseDups

def fromInputs (creator : Address) (plan : List Bundle.Item) (xs : List Request) : List Nat :=
  fromAddresses creator (plan.map (·.target)) xs

def admitsInputs (roots plan : List Bundle.Item) (creator : Address) (tokens : List Address)
    (j : State) (xs : List Request) : Bool :=
  Next.checkCovered (fromInputs creator plan xs) roots plan creator tokens j xs

def InputAuditAt (result : HistoryResult) (roots plan : List Bundle.Item) (creator : Address) (tokens : List Address)
    (j : State) (input : Option (List Request)) : Prop :=
  ∃ xs, input = some xs ∧
    let who := fromInputs creator plan xs
    admitsInputs roots plan creator tokens j xs = true ∧
    Series.Scheduled (Next.withPeers who roots) (Next.checkStep who roots plan) j xs ∧
    ∃ qs k, driveJournal j xs = some (qs,k) ∧
      Audited result roots plan creator tokens j who xs qs k

theorem inputAuditAt {result roots plan creator tokens j input}
    (h : Next.Covered result roots plan creator tokens j)
    (ok : Option.any (admitsInputs roots plan creator tokens j) input = true) :
    InputAuditAt result roots plan creator tokens j input := by
  obtain ⟨xs,eq,pass⟩ := (Option.any_eq_true _ _).mp ok
  exact ⟨xs,eq,pass,h (fromInputs creator plan xs) xs pass⟩

def InputAudit := InputAuditAt serviceSpec.result

theorem inputAudit {roots plan creator tokens j input}
    (h : NetworkHistories.Deployed roots plan creator tokens j)
    (ok : Option.any (admitsInputs roots plan creator tokens j) input = true) :
    InputAudit roots plan creator tokens j input :=
  inputAuditAt h.covered ok

end Hence.Market.Replay.Book
