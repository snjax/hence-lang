import FormalEVM.Flash.GrantRun

namespace FormalEVM.Flash.Grant
open World World.Calls World.Execution
open EVM.Deployment (Receipt base accessFee validCode deposit)
open Creation (Request scope model)
open DSL.Examples.Token (deployed)
set_option maxRecDepth 16000
set_option maxHeartbeats 620000

/-- A separate creation transaction after the two successful creations. The new
    account has nonce 1 and no runtime yet. As in EVM.Deployment the three
    distinct CREATE addresses and a valid transaction envelope are supplied.
    Only the token address and its allowance slot must be cold. -/
def prepare (lender asset : Receipt) (creator : Address) : Option State :=
  match lender,asset with
  | .created p s _, .created a t _ =>
    let storage := fun who : Address =>
      if who = 256 then s.current else if who = 30 then t.current else fun _ => 0
    let image := fun who : Address =>
      if who = 256 then p else if who = 30 then a else if who = 0 then init else []
    let nonce := fun who : Address => if who = 256 ∨ who = 30 ∨ who = 20 then 1 else 0
    some {ledger := {state := {current := storage, original := storage}, code := image, nonce},
          warm := fun who => who == 20 || who == creator}
  | _, _ => none

def pre (lender asset : Request) (creator : Address) :=
  prepare (lender.deploy Flash.init 256) (asset.deploy Token.init 30) creator

structure Installed where
  world : State
  receipt : Outcome
  paid : Nat

def publish (j : State) (runtime : Bytes) :=
  {j with ledger := {j.ledger with code := fun a =>
    if a = 0 then [] else if a = 20 then runtime else j.ledger.code a}}

/-- The successful creation observation only. No account is installed on
    failure. The escrowed code deposit is charged against actual unused gas. -/
def install (j : State) (creator : Address) : Option Installed := do
  guard (init.length ≤ 49152)
  let out ← run j (constructor creator)
  let .returned runtime := out.exit | none
  guard (validCode runtime && decide (deposit runtime ≤ out.gasLeft))
  return ⟨publish out.pending runtime,out,base init + (60000 - out.gasLeft) + deposit runtime⟩

def result (j : State) : Installed :=
  ⟨publish (approved j) Client.code,completed j,107019⟩

theorem installed {j : State} (creator : Address) (ok : Ready j) :
    install j creator = some (result j) := by
  obtain ⟨len,intrinsic,_,_⟩ := price
  unfold install
  rw [execute creator ok,len]
  simp only [completed,intrinsic]
  rfl

structure Funded (lender asset : Request) : Prop where
  nz : asset.creator.val ≠ 0
  check : Token.separated (Creation.cells asset.creator.val) = true
  pool : 157073 + accessFee lender.access ≤ lender.gas
  token : asset.assetPrice ≤ asset.gas

def book (asset : Request) : System := ⟨DSL.empty,granted (model asset).token⟩

def create (lender asset : Request) (creator : Address) :=
  (pre lender asset creator).bind (fun j => install j creator)

structure Certificate (lender asset : Request) (creator : Address) (r : Installed) : Prop where
  built : create lender asset creator = some r
  paid : r.paid = 107019
  returns : r.receipt.exit = .returned Client.code
  calls : r.receipt.observed = [⟨.call 0,child,.returned (EVM.write 32 1),5832⟩]
  localState : DSL.Examples.FlashClient.initializes creator.val [] {result := .success 0} DSL.empty
  effect : Admits (model asset).token
  log : r.world.ledger.state.logs =
    [⟨30,[Token.approvalTopic,20,256],EVM.write 32 limit⟩]
  fields : Linked (scope asset.creator.val) r.world (book asset)
  permit : readToken r.world (.allowance 20 256) = limit

private theorem readyOf {j : State} {s : DSL.State} {k : Token.Scope}
    (profile : Loan.Asset k s j) (layout : Client.Layout k)
    (empty : s Client.permit = 0)
    (image : j.ledger.code 0 = init) (client : j.ledger.code 20 = [])
    (start : j.depth = 0) (cold : j.warm 30 = false)
    (equal : j.ledger.state.original = j.ledger.state.current) (key : j.warmSlot 30 slot = false) :
    Ready j := by
  have fresh : j.ledger.state.current 30 slot = 0 := Eq.trans (profile.rep _ layout.allowance) empty
  exact ⟨image,client,profile.installed,start,cold,fresh,by rw [equal,fresh],key⟩

private theorem grantValue {j : State} {asset : Request}
    (linked : Linked (scope asset.creator.val) j (book asset)) :
    readToken j (.allowance 20 256) = limit := by
  have value : (book asset).token Client.permit = limit := by
    simp [book,granted,DSL.Examples.Token.approveNext,DSL.replace,Client.permit]
  exact Eq.trans (linked.asset.rep _ linked.keys.allowance) value

private theorem afterOf {lender asset : Request} {j : State} (creator : Address)
    (built : pre lender asset creator = some j) (ok : Ready j)
    (pool : j.ledger.code 256 = Flash.code) (idle : j.ledger.state.transient 256 0 = 0)
    (empty : Client.funds j = 0) (logs : j.ledger.state.logs = [])
    (profile : Loan.Asset (scope asset.creator.val) (model asset).token j)
    (layout : Client.Layout (scope asset.creator.val)) :
    Certificate lender asset creator (result j) := by
  have run := installed creator ok
  have initSpec := Client.deployment.initSpec creator.val (by simp [DSL.Ty.fits,creator.isLt])
    {result := .success 0} DSL.empty
  have permission := spec profile.valid
  have rep : Token.Represents (scope asset.creator.val) (updated j) (book asset).token :=
    (records layout profile.rep).1
  have link : Linked (scope asset.creator.val) (result j).world (book asset) := by
    refine ⟨pool,rfl,⟨profile.installed,permission.2,?_,profile.tracked⟩,layout,idle,
      empty,by change 0 < EVM.modulus;decide⟩
    exact fun c tracked => rep c tracked
  refine ⟨by rw [create,built]; exact run,rfl,rfl,rfl,initSpec.mpr ⟨rfl,rfl⟩,permission.1,?_,link,?_⟩
  · change j.ledger.state.logs ++ _ = _
    rw [logs]
    rfl
  · exact grantValue link

theorem bootstrap {lender asset : Request} (funds : Funded lender asset) (creator : Address)
    (cold : (30 : Address) ≠ creator) :
    ∃ r, Certificate lender asset creator r := by
  have layout := Creation.keys funds.check
  obtain ⟨l,_⟩ := Creation.installPrice deployment (by decide) lender 256 funds.pool
  obtain ⟨t,_,reachable,_,rep⟩ := Token.Creation.ready _ 30 _ _ (scope asset.creator.val)
    funds.nz asset.creator.isLt funds.token
  obtain ⟨j,created,profile,image,client,depth,cold,equal,key,pool,idle,empty,logs⟩ :
      ∃ j, pre lender asset creator = some j ∧
        Loan.Asset (scope asset.creator.val) (model asset).token j ∧
        j.ledger.code 0 = init ∧ j.ledger.code 20 = [] ∧ j.depth = 0 ∧ j.warm 30 = false ∧
        j.ledger.state.original = j.ledger.state.current ∧ j.warmSlot 30 slot = false ∧
        j.ledger.code 256 = Flash.code ∧ j.ledger.state.transient 256 0 = 0 ∧
        Client.funds j = 0 ∧ j.ledger.state.logs = [] := by
    unfold pre Request.deploy at *
    rw [l,t]
    exact ⟨_,rfl,⟨rfl,reachable,fun k m => rep.mpr layout.minted k m,layout.keys.move.dest⟩,
      rfl,rfl,rfl,by change (false || ((30 : Address) == creator)) = false; simp [cold],
      rfl,rfl,rfl,rfl,rfl,rfl⟩
  have zero : (model asset).token Client.permit = 0 := by
    simp [model,deployed,funds.nz,DSL.Examples.Token.bal,DSL.Examples.Token.limit,
      Client.permit,DSL.replace,DSL.empty]
  have ok := readyOf profile layout.keys zero image client depth cold equal key
  exact ⟨_,afterOf creator created ok pool idle empty logs profile layout.keys⟩

end FormalEVM.Flash.Grant
