import Hence.Market.RootInputs

/-! A deployment can certify all cells of a fixed set of participants up front.
    Input admission is still checked for every frame. No storage-conflict
    alternative is allowed in this result, even for previously unused cells. -/
namespace Hence.Market.Replay.Book
open World World.Execution Proof IR.Auto IR.Auto.ServiceReplay

open Batch.ValueReplay

private def addresses (sender owner : Address) (value : Nat) (data : EVM.Bytes) : List Nat :=
  let frame : Frame := ⟨owner,owner,sender,value,data,0,false⟩
  (TokenPeers.boundary frame).message.touched.flatMap fun
    | .balance a => [a]
    | .allowance a b => [a,b]

/-- Use the canonical token footprint to include address arguments that never
    occur as transaction senders or ETH recipients. LP approval, allowance and
    transferFrom have the same ABI. This inferred set is only a candidate.
    The independent admission check uses actual entered frames. -/
def accounts (opening : Balances) (ts : List Transaction) : List Nat :=
  let extra := ts.flatMap fun t =>
    addresses t.sender t.target t.value t.input ++ t.children.flatMap fun c =>
      let value := match c.kind with | .call v => v | _ => 0
      addresses c.sender c.target value c.input
  (0 :: opening.map (·.1.val) ++ extra).eraseDups

def pairs (who : List Nat) := who.flatMap fun a => who.map (a,·)

def cells (who : List Nat) := who.map Token.Cell.balance ++
  (pairs who).map (fun (a,b) => Token.Cell.allowance a b)

def ready (who : List Nat) (creator : Address) : Bool :=
  who.contains creator.val && uniqueKeys (pairs who) && TokenPeers.separate (cells who)

def rules (lp exchange actions : List Nat) (boot body : EVM.Bytes) (base total : Nat) (who : List Nat) :
    ServiceRoots.Checks (networkSpec lp exchange actions boot body base total) where
  scope := fun _ a b => (a,b) ∈ pairs who
  separate := fun _ => uniqueKeys (pairs who)
  admit := inBook (pairs who)
  valid := uniqueKeys.sound
  allowed _ h := inBook.sound h

/-- Keep the expensive separation check outside the per-history predicate.
    Reuse one journal for the root, child and token checks. -/
def check (who : List Nat) (roots plan : List Bundle.Item) (tokens : List Address)
    (j : State) (xs : List Request) : Bool :=
  match JournalTree.collect j xs with
  | none => false
  | some (qs,_,trees) =>
    let ps := pairs who
    let ks := cells who
    let sites := Bundle.sites roots
    let admit := fun u f => !sites.contains f.owner || inBook ps u f
    ServiceRoots.checkRoots plan admit qs && trees.all (· admit) &&
      tokens.all fun x => (TokenPeers.calls x qs).all fun b => b.message.touched.all ks.contains

def Certified (lp exchange actions : List Nat) (boot body : EVM.Bytes) (base total : Nat)
    (roots plan : List Bundle.Item) (creator : Address) (tokens : List Address) (j : State)
    (who : List Nat) (workload : Option (List Request)) : Prop :=
  ready who creator = true ∧ workload.any (check who roots plan tokens j) = true ∧
  ∀ xs, check who roots plan tokens j xs = true →
    ∃ qs k, driveJournal j xs = some (qs,k) ∧
      (rules lp exchange actions boot body base total who).Projected roots plan j xs qs k ∧
      ∀ x ∈ tokens, TokenPeers.AccountedOn (cells who) x creator j qs k

theorem certify {lp exchange actions : List Nat} {boot body : EVM.Bytes} {base total : Nat}
    {roots plan : List Bundle.Item} {j : State} {creator : Address} {tokens : List Address}
    {who : List Nat} {workload : Option (List Request)}
    (installed : Bundle.Installed plan j)
    (linked : ∀ d ∈ plan, ServiceNetwork d plan j Coverage.Ordinary)
    (subset : roots ⊆ plan)
    (models : ∀ d ∈ roots, (networkSpec lp exchange actions boot body base total).Rule d)
    (origins : ∀ x ∈ tokens, TokenPeers.Origin x creator j)
    (ok : ready who creator = true) (used : workload.any (check who roots plan tokens j) = true) :
    Certified lp exchange actions boot body base total roots plan creator tokens j who workload := by
  refine ⟨ok,used,?_⟩
  simp only [ready,Bool.and_eq_true,List.contains_iff_mem] at ok
  intro xs pass
  unfold check at pass
  split at pass
  · contradiction
  next qs k trees collected =>
    simp only [Bool.and_eq_true] at pass
    obtain ⟨⟨top,child⟩,peers⟩ := pass
    let c := rules lp exchange actions boot body base total who
    have played := (JournalTree.sound collected).1
    have scan : c.cached roots plan qs trees = true :=
      Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
        ⟨top,List.all_eq_true.mpr (fun _ _ => ok.1.2)⟩,child⟩
    rw [c.cached_eq collected] at scan
    refine ⟨qs,k,played,c.project installed linked subset models played scan,?_⟩
    intro x hx
    refine TokenPeers.fromOriginOn (origins x hx) played (fun q h =>
      beq_iff_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (List.all_eq_true.mp top q h)).1).2)
      (TokenPeers.separate.sound ok.2) (List.mem_append_left _ (List.mem_map_of_mem ok.1.1)) ?_
    simp only [List.all_eq_true,List.contains_iff_mem] at peers
    exact peers x hx

end Hence.Market.Replay.Book
