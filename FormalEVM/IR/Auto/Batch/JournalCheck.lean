import FormalEVM.IR.Auto.Batch.JournalPartition
import FormalEVM.IR.Auto.Batch.JournalDialogue
import FormalEVM.IR.Auto.Batch.JournalPolicy

/-! Compute one execution tree for a batch of independent journal checks.
    No tree or intermediate state is supplied by the prover. The projections
    recover the original statements, including the plain EVM execution. -/
namespace FormalEVM.IR.Auto.Batch.JournalReplay
open World World.Execution ServiceReplay
attribute [local irreducible] play driveJournal

variable {σ : Type} (m : ProjectReplay.Model σ) (models : Models)
  (d : Option Deployment) (xs : List Request) (keys : Keys) (token : Address)
  (catalog : Catalogs) (program : DSL.Bounded.Program)
  (acceptsInput : EVM.Input → Prop) [∀ i, Decidable (acceptsInput i)] (writer view count : Nat)

/-- For a nonpayable network, separately compare the ending ETH ledger with
    the gas bills obtained from the executed receipts. Include every root
    sender, every deployment and any explicitly funded account. -/
def accounts (a : Deployment) (xs : List Request) : List Address :=
  ((xs.map (·.frame.sender)) ++ Proof.Bundle.sites a.network ++
    ((a.creates.head?.map (·.initialFunds)).getD []).map Prod.fst).eraseDups

def billed (xs : List Request) (samples : List Sample) (addr : Address) : Nat :=
  ((xs.zip samples).map fun (i,q) =>
    if addr = i.frame.sender then q.tx.used * i.fee.getD 0 else 0).sum

def Balanced (d : Option Deployment) (xs : List Request) : Prop :=
  ∃ a samples k, d = some a ∧ play a.entry xs = some (samples,k) ∧
    driveJournal a.entry xs = some (samples.map Sample.record,k) ∧
    ∀ addr ∈ accounts a xs,
      k.ledger.balance addr + billed xs samples addr = a.entry.ledger.balance addr

def checkBalances (a : Deployment) (xs : List Request) (samples : List Sample) (k : State) : Bool :=
  (accounts a xs).all fun addr =>
    k.ledger.balance addr + billed xs samples addr == a.entry.ledger.balance addr

def checkJournal : Bool :=
  d.any fun a => (play a.entry xs).any fun result =>
    let samples := result.1
    let qs := samples.map Sample.record
    let visited := Leaf.Ledger.collect token (visits qs)
    direct a xs && accepts a.network keys qs && checkBalances a xs samples result.2 &&
    (if h : Leaf.Ledger.separated visited = true then
       let c := catalog ⟨visited,h⟩
       decide ((partitionOf c token program writer qs).map Prod.fst = some count) &&
       coversWriter c token acceptsInput qs
     else false) &&
    ((collect m models a samples token writer view).toOption.any fun rows =>
       rows.length == count && rows.map (·.parent) == selected token writer samples &&
       rows.all (Visit.valid m a.client.target))

structure CheckedJournal : Prop where
  balanced : Balanced d xs
  probed : d.any (fun a => complete a xs) = true
  eligible : Eligible d keys xs
  localABI : (partition d xs token catalog program writer).map Prod.fst = some count
  written : checkWriter d xs token catalog acceptsInput = true
  audited : divergence m models d xs = none
  queries : Dialogues m models d xs token writer view count

variable {m models d xs keys token catalog program acceptsInput writer view count}

theorem checkJournal.sound
    (checked : checkJournal m models d xs keys token catalog program acceptsInput writer view count = true) :
    CheckedJournal m models d xs keys token catalog program acceptsInput writer view count := by
  cases d with
  | none => contradiction
  | some a =>
    cases h : play a.entry xs with
    | none => simp [checkJournal,h] at checked
    | some result =>
      have played := (play_erase a.entry xs).symm
      rw [h] at played
      simp only [checkJournal,Option.any_some,h,Bool.and_eq_true] at checked
      obtain ⟨⟨⟨⟨envelope,allowed⟩,fees⟩,book⟩,dialogue⟩ := checked
      have audit : auditSamples m models a result.1 = none := by
        cases rowEq : (collect m models a result.1 token writer view).toOption with
        | none => rw [rowEq] at dialogue; contradiction
        | some rows => exact collect_audited rowEq
      split at book
      next sep =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at book
        refine ⟨⟨a,_,_,rfl,h,played,?_⟩,?_,admits.sound ?_,?_,?_,?_,dialogues ?_⟩
        · simpa only [checkBalances,List.all_eq_true,beq_iff_eq] using fees
        · simp [complete,envelope,played]
        · simp only [admits,ready,h,Option.any_some,allowed]
        · simpa only [partition,played,Option.map_some,bind,Option.bind,sep,↓reduceDIte] using book.1
        · simpa only [checkWriter,played,Option.map_some,Option.any_some,sep,↓reduceDIte] using book.2
        · simpa only [divergence,h,bind,Option.bind] using audit
        · simpa only [checkDialogues,Option.any_some,h] using dialogue
      next => contradiction

end FormalEVM.IR.Auto.Batch.JournalReplay
