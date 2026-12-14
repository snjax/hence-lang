import FormalEVM.Flash.Allowance.Run

namespace FormalEVM.Flash.Allowance
open Grant (constructor Installed publish keys slot cells Placement Budget Funded)
open World World.Calls World.Execution
open EVM.Deployment (base validCode deposit)
open Creation (Request scope model)
open DSL.Examples.Token (deployed)
set_option maxRecDepth 16000
set_option maxHeartbeats 620000

variable (n : Nat) (a : Address)

/-- Change only the private initcode image at zero in the original fresh world.
    The public borrower address remains empty until publication. -/
def pre (lender asset : Request) (creator : Address) : Option State :=
  (Grant.pre a lender asset creator).map fun j =>
    {j with ledger := {j.ledger with code := fun x => if x = 0 then init n else j.ledger.code x}}

/-- The successful creation observation only. No account is installed on
    failure. The escrowed code deposit is charged against actual unused gas. -/
def install (j : State) (creator : Address) : Option Installed := do
  guard ((init n).length ≤ 49152)
  let out ← run j (constructor a creator)
  let .returned runtime := out.exit | none
  guard (validCode runtime && decide (deposit runtime ≤ out.gasLeft))
  return ⟨publish a out.pending runtime,out,base (init n) + (60000 - out.gasLeft) + deposit runtime⟩

/-- Payment includes the byte-dependent intrinsic fee, execution and code deposit. -/
def paid := base (init n) + (60000 - (27326 + replyGas n - 47)) + deposit Client.code

def result (j : State) : Installed :=
  ⟨publish a (approved n a j) Client.code,completed n a j,paid n⟩

theorem installed {j : State} (creator : Address) (ok : Ready n a j) :
    install n a j creator = some (result n a j) := by
  have depositPaid : deposit Client.code ≤ 27326 + replyGas n - 47 := by
    rw [Grant.price.2.2.2]
    omega
  unfold install
  rw [execute n a creator ok,length]
  change (do
    guard (validCode Client.code && decide (deposit Client.code ≤ 27326 + replyGas n - 47))
    pure (result n a j)) = some (result n a j)
  rw [Grant.price.2.2.1,decide_eq_true depositPaid]
  rfl

def opened (asset : Request) : System := ⟨DSL.empty,granted n a (model asset).token⟩

def create (lender asset : Request) (creator : Address) :=
  (pre n a lender asset creator).bind (fun j => install n a j creator)

/-- Runtime and storage established at any independent, supplied borrower address.
    CREATE-address derivation is outside the transaction execution model. -/
structure Launch (n : Nat) (a : Address) (lender asset : Request) (creator : Address) (r : Installed) : Prop where
  built : create n a lender asset creator = some r
  payment : r.paid = paid n
  returns : r.receipt.exit = .returned Client.code
  calls : r.receipt.observed = [⟨.call 0,child n a,.returned (EVM.write 32 1),replyGas n⟩]
  localState : DSL.Examples.FlashClient.initializes creator.val [] {result := .success 0} DSL.empty
  effect : Admits n a (model asset).token
  log : r.world.ledger.state.logs =
    [⟨30,[Token.approvalTopic,a.val,256],EVM.write 32 n⟩]
  site : Placement a
  pool : r.world.ledger.code 256 = Flash.code
  borrower : r.world.ledger.code a = Client.code
  token : Loan.Asset (keys a asset) (opened n a asset).token r.world
  idle : r.world.ledger.state.transient 256 0 = 0
  empty : Client.funds r.world = 0
  permit : readToken r.world (.allowance a.val 256) = n

private theorem permitOf {asset : Request} {j : State} (nz : a.val ≠ 0)
    (tracked : keys a asset (.allowance a.val 256))
    (rep : Token.Represents (keys a asset) (project j 30) (opened n a asset).token) :
    readToken j (.allowance a.val 256) = n := by
  have value : (opened n a asset).token (DSL.Examples.Token.limit a.val 256) = n := by
    simp [opened,granted,DSL.Examples.Token.approveNext,DSL.replace,nz]
  exact Eq.trans (rep _ tracked) value

private theorem afterOf {lender asset : Request} {j : State} (creator : Address)
    (site : Placement a) (built : pre n a lender asset creator = some j) (ok : Ready n a j)
    (pool : j.ledger.code 256 = Flash.code) (idle : j.ledger.state.transient 256 0 = 0)
    (empty : Client.funds j = 0) (logs : j.ledger.state.logs = [])
    (profile : Loan.Asset (keys a asset) (model asset).token j)
    (tracked : keys a asset (.allowance a.val 256))
    (apart : Token.Apart (keys a asset) (.allowance a.val 256)) :
    Launch n a lender asset creator (result n a j) := by
  have run := installed n a creator ok
  have initSpec := Client.deployment.initSpec creator.val (by simp [DSL.Ty.fits,creator.isLt])
    {result := .success 0} DSL.empty
  have permission := spec n a ok.word ok.nz profile.valid
  have rep : Token.Represents (keys a asset) (updated n a j) (opened n a asset).token :=
    (records n a ok.nz apart profile.rep).1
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
  · exact permitOf n a ok.nz tracked (fun c mem => rep c mem)

theorem launch (word : n < EVM.modulus) {lender asset : Request} (site : Placement a)
    (funds : Budget a lender asset) (creator : Address) (cold : (30 : Address) ≠ creator) :
    ∃ r, Launch n a lender asset creator r := by
  have nz : a.val ≠ 0 := fun h => site.nz (Fin.ext h)
  have issued : keys a asset (.balance asset.creator.val) := .head _
  have tracked : keys a asset (.allowance a.val 256) := .tail _ (.tail _ (.tail _ (.head _)))
  have distinct := @Token.separated_sound _ funds.check
  obtain ⟨l,_⟩ := Creation.installPrice deployment (by decide) lender 256 funds.pool
  obtain ⟨t,_,reachable,_,rep⟩ := Token.Creation.ready _ 30 _ _ (keys a asset)
    funds.nz asset.creator.isLt funds.token
  obtain ⟨j,created,profile,image,client,depth,unused,equal,key,pool,idle,empty,logs⟩ :
      ∃ j, pre n a lender asset creator = some j ∧
        Loan.Asset (keys a asset) (model asset).token j ∧
        j.ledger.code 0 = init n ∧ j.ledger.code a = [] ∧ j.depth = 0 ∧ j.warm 30 = false ∧
        j.ledger.state.original = j.ledger.state.current ∧ j.warmSlot 30 (slot a) = false ∧
        j.ledger.code 256 = Flash.code ∧ j.ledger.state.transient 256 0 = 0 ∧
        Client.funds j = 0 ∧ j.ledger.state.logs = [] := by
    unfold pre Grant.pre Request.deploy at *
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
  have ok : Ready n a j :=
    ⟨word,nz,image,client,profile.installed,depth,unused,fresh,by rw [equal,fresh],key⟩
  exact ⟨_,afterOf n a creator site created ok pool idle empty logs profile tracked (distinct tracked)⟩

variable [ClientSite]

abbrev book := opened n borrowerSite

structure Certificate (n : Nat) (lender asset : Request) (creator : Address) (r : Installed) : Prop
    extends Launch n borrowerSite lender asset creator r where
  fields : Linked (scope asset.creator.val) r.world (book n asset)

theorem Launch.linked {lender asset : Request} {creator : Address} {r : Installed}
    (done : Launch n borrowerSite lender asset creator r)
    (check : Token.separated (cells borrowerSite asset.creator.val) = true) :
    Certificate n lender asset creator r :=
  ⟨done,done.pool,done.borrower,done.token,(Creation.keys check).keys,
    done.idle,done.empty,by change 0 < EVM.modulus;decide⟩

theorem bootstrap (word : n < EVM.modulus) {lender asset : Request} (funds : Funded lender asset) (creator : Address)
    (cold : (30 : Address) ≠ creator) :
    ∃ r, Certificate n lender asset creator r := by
  have site : Placement borrowerSite :=
    ⟨Client.borrowerNonzero,fun eq => borrowerDistinct (congrArg Fin.val eq),
      fun eq => borrowerIndependent (congrArg Fin.val eq),borrowerNative⟩
  obtain ⟨r,done⟩ := launch n borrowerSite word site funds creator cold
  exact ⟨r,Launch.linked n done funds.check⟩

end FormalEVM.Flash.Allowance
