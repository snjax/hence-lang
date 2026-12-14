import FormalEVM.Flash.GrantRun

namespace FormalEVM.Flash.Grant
open World World.Calls World.Execution
open EVM.Deployment (Receipt base accessFee validCode deposit)
open Creation (Request scope model)
open DSL.Examples.Token (deployed)
set_option maxRecDepth 16000
set_option maxHeartbeats 620000

variable (a : Address)

/-- A separate creation transaction after the two successful creations. The new
    account has nonce 1 and no runtime yet. As in EVM.Deployment the three
    distinct CREATE addresses and a valid transaction envelope are supplied.
    Only the token address and its allowance slot must be cold. -/
def prepare (lender asset : Receipt) (creator : Address) : Option State :=
  match lender,asset with
  | .created p s _, .created erc t _ =>
    let storage := fun who : Address =>
      if who = 256 then s.current else if who = 30 then t.current else fun _ => 0
    let image := fun who : Address =>
      if who = 256 then p else if who = 30 then erc else if who = 0 then init else []
    let nonce := fun who : Address => if who = 256 ∨ who = 30 ∨ who = a then 1 else 0
    some {ledger := {state := {current := storage, original := storage}, code := image, nonce},
          warm := fun who => who == a || who == creator}
  | _, _ => none

def pre (lender asset : Request) (creator : Address) :=
  prepare a (lender.deploy Flash.init 256) (asset.deploy Token.init 30) creator

structure Installed where
  world : State
  receipt : Outcome
  paid : Nat

def publish (j : State) (runtime : Bytes) :=
  {j with ledger := {j.ledger with code := fun b =>
    if b = 0 then [] else if b = a then runtime else j.ledger.code b}}

/-- The successful creation observation only. No account is installed on
    failure. The escrowed code deposit is charged against actual unused gas. -/
def install (j : State) (creator : Address) : Option Installed := do
  guard (init.length ≤ 49152)
  let out ← run j (constructor a creator)
  let .returned runtime := out.exit | none
  guard (validCode runtime && decide (deposit runtime ≤ out.gasLeft))
  return ⟨publish a out.pending runtime,out,base init + (60000 - out.gasLeft) + deposit runtime⟩

def result (j : State) : Installed :=
  ⟨publish a (approved a j) Client.code,completed a j,107019⟩

theorem installed {j : State} (creator : Address) (ok : Ready a j) :
    install a j creator = some (result a j) := by
  obtain ⟨len,intrinsic,_,_⟩ := price
  unfold install
  rw [execute a creator ok,len]
  simp only [completed,intrinsic]
  rfl

structure Placement (a : Address) : Prop where
  nz : a ≠ 0
  pool : a ≠ 256
  token : a ≠ 30
  ordinary : precompile a = false

def cells (sender : Nat) : List Token.Cell :=
  [.balance sender,.balance a.val,.balance 256,.allowance a.val 256]

def keys (asset : Request) := Token.tracked (cells a asset.creator.val)

structure Budget (a : Address) (lender asset : Request) : Prop where
  nz : asset.creator.val ≠ 0
  check : Token.separated (cells a asset.creator.val) = true
  pool : 157073 + accessFee lender.access ≤ lender.gas
  token : asset.assetPrice ≤ asset.gas

def opened (asset : Request) : System := ⟨DSL.empty,granted a (model asset).token⟩

def create (lender asset : Request) (creator : Address) :=
  (pre a lender asset creator).bind (fun j => install a j creator)

/-- Runtime and storage established at any independent, supplied borrower address.
    CREATE-address derivation is outside the transaction execution model. -/
structure Launch (a : Address) (lender asset : Request) (creator : Address) (r : Installed) : Prop where
  built : create a lender asset creator = some r
  paid : r.paid = 107019
  returns : r.receipt.exit = .returned Client.code
  calls : r.receipt.observed = [⟨.call 0,child a,.returned (EVM.write 32 1),5832⟩]
  localState : DSL.Examples.FlashClient.initializes creator.val [] {result := .success 0} DSL.empty
  effect : Admits a (model asset).token
  log : r.world.ledger.state.logs =
    [⟨30,[Token.approvalTopic,a.val,256],EVM.write 32 limit⟩]
  site : Placement a
  pool : r.world.ledger.code 256 = Flash.code
  borrower : r.world.ledger.code a = Client.code
  token : Loan.Asset (keys a asset) (opened a asset).token r.world
  idle : r.world.ledger.state.transient 256 0 = 0
  empty : Client.funds r.world = 0
  permit : readToken r.world (.allowance a.val 256) = limit

private theorem permitOf {asset : Request} {j : State} (nz : a.val ≠ 0)
    (tracked : keys a asset (.allowance a.val 256))
    (rep : Token.Represents (keys a asset) (project j 30) (opened a asset).token) :
    readToken j (.allowance a.val 256) = limit := by
  have value : (opened a asset).token (DSL.Examples.Token.limit a.val 256) = limit := by
    simp [opened,granted,DSL.Examples.Token.approveNext,DSL.replace,nz]
  exact Eq.trans (rep _ tracked) value

private theorem afterOf {lender asset : Request} {j : State} (creator : Address)
    (site : Placement a) (built : pre a lender asset creator = some j) (ok : Ready a j)
    (pool : j.ledger.code 256 = Flash.code) (idle : j.ledger.state.transient 256 0 = 0)
    (empty : Client.funds j = 0) (logs : j.ledger.state.logs = [])
    (profile : Loan.Asset (keys a asset) (model asset).token j)
    (tracked : keys a asset (.allowance a.val 256))
    (apart : Token.Apart (keys a asset) (.allowance a.val 256)) :
    Launch a lender asset creator (result a j) := by
  have run := installed a creator ok
  have initSpec := Client.deployment.initSpec creator.val (by simp [DSL.Ty.fits,creator.isLt])
    {result := .success 0} DSL.empty
  have permission := spec a ok.nz profile.valid
  have rep : Token.Represents (keys a asset) (updated a j) (opened a asset).token :=
    (records a ok.nz apart profile.rep).1
  refine ⟨by rw [create,built]; exact run,rfl,rfl,rfl,initSpec.mpr ⟨rfl,rfl⟩,permission.1,?_,
    site,?_,?_,⟨?_,permission.2,?_,profile.tracked⟩,idle,empty,?_⟩
  · change j.ledger.state.logs ++ _ = _
    rw [logs]
    rfl
  · change (if (256 : Address) = 0 then [] else
        if (256 : Address) = a then Client.code else j.ledger.code 256) = _
    simp [Ne.symm site.pool,pool]
  · change (if a = 0 then [] else if a = a then Client.code else j.ledger.code a) = _
    simp [site.nz]
  · change (if (30 : Address) = 0 then [] else
        if (30 : Address) = a then Client.code else j.ledger.code 30) = _
    simp [Ne.symm site.token,profile.installed]
  · exact fun c mem => rep c mem
  · exact permitOf a ok.nz tracked (fun c mem => rep c mem)

theorem launch {lender asset : Request} (site : Placement a)
    (funds : Budget a lender asset) (creator : Address) (cold : (30 : Address) ≠ creator) :
    ∃ r, Launch a lender asset creator r := by
  have nz : a.val ≠ 0 := fun h => site.nz (Fin.ext h)
  have issued : keys a asset (.balance asset.creator.val) := .head _
  have tracked : keys a asset (.allowance a.val 256) := .tail _ (.tail _ (.tail _ (.head _)))
  have distinct := @Token.separated_sound _ funds.check
  obtain ⟨l,_⟩ := Creation.installPrice deployment (by decide) lender 256 funds.pool
  obtain ⟨t,_,reachable,_,rep⟩ := Token.Creation.ready _ 30 _ _ (keys a asset)
    funds.nz asset.creator.isLt funds.token
  obtain ⟨j,created,profile,image,client,depth,unused,equal,key,pool,idle,empty,logs⟩ :
      ∃ j, pre a lender asset creator = some j ∧
        Loan.Asset (keys a asset) (model asset).token j ∧
        j.ledger.code 0 = init ∧ j.ledger.code a = [] ∧ j.depth = 0 ∧ j.warm 30 = false ∧
        j.ledger.state.original = j.ledger.state.current ∧ j.warmSlot 30 (slot a) = false ∧
        j.ledger.code 256 = Flash.code ∧ j.ledger.state.transient 256 0 = 0 ∧
        Client.funds j = 0 ∧ j.ledger.state.logs = [] := by
    unfold pre Request.deploy at *
    rw [l,t]
    refine ⟨_,rfl,⟨rfl,reachable,fun k m => rep.mpr (distinct issued) k m,
        .tail _ (.tail _ (.head _))⟩,rfl,?_,rfl,?_,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · simp only [ite_eq_right site.pool,ite_eq_right site.token,ite_eq_right site.nz]
    · change (((30 : Address) == a) || ((30 : Address) == creator)) = false
      simp [Ne.symm site.token,cold]
  have zero : (model asset).token (DSL.Examples.Token.limit a.val 256) = 0 := by
    simp [model,deployed,funds.nz,DSL.Examples.Token.bal,DSL.Examples.Token.limit,
      DSL.replace,DSL.empty]
  have fresh : j.ledger.state.current 30 (slot a) = 0 := (profile.rep _ tracked).trans zero
  have ok : Ready a j :=
    ⟨nz,image,client,profile.installed,depth,unused,fresh,by rw [equal,fresh],key⟩
  exact ⟨_,afterOf a creator site created ok pool idle empty logs profile tracked (distinct tracked)⟩

variable [ClientSite]

abbrev Funded := Budget borrowerSite
abbrev book := opened borrowerSite

structure Certificate (lender asset : Request) (creator : Address) (r : Installed) : Prop
    extends Launch borrowerSite lender asset creator r where
  fields : Linked (scope asset.creator.val) r.world (book asset)

theorem Launch.linked {lender asset : Request} {creator : Address} {r : Installed}
    (done : Launch borrowerSite lender asset creator r)
    (check : Token.separated (cells borrowerSite asset.creator.val) = true) :
    Certificate lender asset creator r :=
  ⟨done,done.pool,done.borrower,done.token,(Creation.keys check).keys,
    done.idle,done.empty,by change 0 < EVM.modulus;decide⟩

theorem bootstrap {lender asset : Request} (funds : Funded lender asset) (creator : Address)
    (cold : (30 : Address) ≠ creator) :
    ∃ r, Certificate lender asset creator r := by
  have site : Placement borrowerSite :=
    ⟨Client.borrowerNonzero,fun eq => borrowerDistinct (congrArg Fin.val eq),
      fun eq => borrowerIndependent (congrArg Fin.val eq),borrowerNative⟩
  obtain ⟨r,done⟩ := launch borrowerSite site funds creator cold
  exact ⟨r,done.linked funds.check⟩

end FormalEVM.Flash.Grant
