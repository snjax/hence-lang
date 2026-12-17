import FormalEVM.IR.Auto.Batch.ProjectReplay

/-! Build the creation prefix from input data. No post-state, gas usage, logs,
    or returned code are supplied by the caller. ProjectReplay.checkUsing still
    checks address occupancy and executes the whole prefix in order. -/
namespace FormalEVM.IR.Auto.Batch.ProjectReplay
open World World.Execution

structure CreateInput where
  index : Nat
  sender : Address
  target : Address
  input : Bytes
  limit : Nat
  now : Fin EVM.modulus
  access : EVM.Deployment.AccessList := []

def CreateInput.receipt (images : Images) (d : CreateInput) : Option Transaction := do
  guard (Access.valid d.access)
  let (boot, image) ← images[d.index]?
  let .created code post gas := Creation.run (boot ++ d.input)
      ⟨d.now, d.sender, d.target, 0, d.limit, d.access⟩ | none
  if image.isEmpty || code != image then none else
    return ⟨some d.index, d.sender, d.target, d.input, d.limit, gas, d.now,
      .returned code, post.logs, [], d.access, []⟩

def materialize (images : Images) (ds : List CreateInput) : Option (List Transaction) :=
  if ds.any fun d => Calls.precompile d.target || ds.any (·.sender == d.target) then none
  else ds.mapM (CreateInput.receipt images)

abbrev Funds := List (Address × Nat)

/-- Only successful, local, zero-endowment CREATEs. Constructors in this
    model have no access to an external balance and cannot enter a peer.
    Charge the full limit before each constructor, return unused gas to
    that same sender, and carry the result into the next transaction. -/
def settleCreates (accounts : Funds) (prices : List (Option Nat))
    (ts : List Transaction) : Except Nat Funds := do
  if prices.length != ts.length || !(accounts.map Prod.fst).Nodup ||
      (accounts.map Prod.snd).sum ≥ EVM.modulus then throw 0
  let mut funds := accounts
  for t in ts, price in prices, i in [:ts.length] do
    if t.deploy.isNone || t.used > t.limit || t.limit ≥ 2^64 then throw i
    if let some p := price then
      let before := (funds.lookup t.sender).getD 0
      let advance := t.limit * p
      if Calls.precompile t.sender || p ≥ EVM.modulus || before < advance then throw i
      let after := before - advance + (t.limit - t.used) * p
      funds := funds.map fun (a,b) => (a, if a == t.sender then after else b)
  return funds

def createBill (ts : List Transaction) (prices : List (Option Nat)) (a : Address) : Nat :=
  ((ts.zip prices).map fun (t,p) => if t.sender = a then t.used * p.getD 0 else 0).sum

/-- A second computation compares the net charge to the ETH ledger used
    by the replay. The completion test also rejects malformed inputs. -/
def creationPaid (start : Funds) (prices : List (Option Nat)) (ts : List Transaction)
    (j : State) : Bool :=
  (settleCreates start prices ts).toOption.any fun funds =>
    let keys := (ts.map (·.sender) ++ ts.map (·.target) ++ start.map Prod.fst).eraseDups
    keys.all fun a =>
      j.ledger.balance a == (funds.lookup a).getD 0 &&
      j.ledger.balance a + createBill ts prices a == (start.lookup a).getD 0

end FormalEVM.IR.Auto.Batch.ProjectReplay
