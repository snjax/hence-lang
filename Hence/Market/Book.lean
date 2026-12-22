import Hence.IR.Auto.AddressBook
import Hence.IR.Auto.Batch.FundedInputs
import Hence.Market.Histories

/-! A deployment can certify all cells of a fixed set of participants up front.
    Input admission is still checked for every frame. No storage-conflict
    alternative is allowed in this result, even for previously unused cells. -/
namespace Hence.Market.Replay.Book
open World World.Execution Proof IR.Auto IR.Auto.ServiceReplay

open Batch.ValueReplay AddressBook

private def addresses (sender owner : Address) (value : Nat) (data : EVM.Bytes) : List Nat :=
  let frame : Frame := ⟨owner,owner,sender,value,data,0,false⟩
  participants frame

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

def ready (who : List Nat) (creator : Address) : Bool :=
  who.contains creator.val && uniqueKeys (pairs who) && TokenPeers.separate (cells who)

def rules (result : HistoryResult) (who : List Nat) :
    ServiceRoots.Checks (historyInterface result) where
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
    let sites := Bundle.sites roots
    let admit := fun u f => !sites.contains f.owner || inBook ps u f
    ServiceRoots.checkRoots plan admit qs && trees.all (· admit) &&
      tokens.all fun x => AddressBook.covers who x qs

def Certified (result : HistoryResult)
    (roots plan : List Bundle.Item) (creator : Address) (tokens : List Address) (j : State)
    (who : List Nat) (workload : Option (List Request)) : Prop :=
  ready who creator = true ∧ workload.any (check who roots plan tokens j) = true ∧
  ∀ xs, check who roots plan tokens j xs = true →
    ∃ qs k, driveJournal j xs = some (qs,k) ∧
      (rules result who).Projected roots plan j xs qs k ∧
      ∀ x ∈ tokens, TokenPeers.AccountedOn (cells who) x creator j qs k

/-- Certify checked requests from an installed state. This rule only
    covers histories that pass the concrete journal and address checks. -/
theorem certifyAt {result : HistoryResult}
    {roots plan : List Bundle.Item} {j : State} {creator : Address} {tokens : List Address}
    {who : List Nat} {workload : Option (List Request)}
    (installed : Bundle.Installed plan j)
    (start : ∀ d ∈ roots, j.ledger.state.current d.target = d.post.current)
    (subset : roots ⊆ plan)
    (models : ∀ d ∈ roots, (historyInterface result).Rule d)
    (origins : ∀ x ∈ tokens, TokenPeers.Origin x creator j)
    (ok : ready who creator = true) (used : workload.any (check who roots plan tokens j) = true) :
    Certified result roots plan creator tokens j who workload := by
  refine ⟨ok,used,?_⟩
  simp only [ready,Bool.and_eq_true,List.contains_iff_mem] at ok
  intro xs pass
  unfold check at pass
  split at pass
  · contradiction
  next qs k trees collected =>
    simp only [Bool.and_eq_true] at pass
    obtain ⟨⟨top,child⟩,peers⟩ := pass
    let c := rules result who
    have played := (JournalTree.sound collected).1
    have scan : c.cached roots plan qs trees = true :=
      Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
        ⟨top,List.all_eq_true.mpr (fun _ _ => ok.1.2)⟩,child⟩
    rw [c.cached_eq collected] at scan
    refine ⟨qs,k,played,c.projectAdmittedAt installed start subset models played
      (ServiceRoots.Checks.scan.sound c installed played scan),?_⟩
    intro x hx
    refine TokenPeers.fromOriginOn (origins x hx) played (fun q h =>
      beq_iff_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (List.all_eq_true.mp top q h)).1).2)
      (TokenPeers.separate.sound ok.2) (List.mem_append_left _ (List.mem_map_of_mem ok.1.1)) ?_
    exact AddressBook.covers.iff.mp (List.all_eq_true.mp peers x hx)

theorem certify {result : HistoryResult}
    {roots plan : List Bundle.Item} {j : State} {creator : Address} {tokens : List Address}
    {who : List Nat} {workload : Option (List Request)}
    (installed : Bundle.Installed plan j)
    (linked : ∀ d ∈ plan, ServiceNetwork d plan j Coverage.Ordinary)
    (subset : roots ⊆ plan)
    (models : ∀ d ∈ roots, (historyInterface result).Rule d)
    (origins : ∀ x ∈ tokens, TokenPeers.Origin x creator j)
    (ok : ready who creator = true) (used : workload.any (check who roots plan tokens j) = true) :
    Certified result roots plan creator tokens j who workload :=
  certifyAt installed (fun d h => (linked d (subset h)).start)
    subset models origins ok used

/-- Reuse the recorded witness to show that the input-only policy admits
    the workload. Its decision does not consult a supplied result or slot list. -/
theorem Certified.withAdmission {result : HistoryResult}
    {roots plan : List Bundle.Item} {j : State} {creator : Address} {tokens : List Address}
    {who : List Nat} {workload : Option (List Request)}
    (h : Certified result roots plan creator tokens j who workload)
    (installed : Bundle.Installed plan j)
    (linked : ∀ d ∈ plan, ServiceNetwork d plan j Coverage.Ordinary) :
    Certified result roots plan creator tokens j who workload ∧
      ServiceRoots.Decides plan j ∧ workload.any (ServiceRoots.admission plan j) = true := by
  have decides := ServiceRoots.decideAdmission installed linked
  refine ⟨h,decides,?_⟩
  obtain ⟨_,used,accept⟩ := h
  cases workload with
  | none => contradiction
  | some xs =>
    obtain ⟨_,_,_,projected,_⟩ := accept xs used
    exact (decides xs).mpr (projected.1.roots.mapDomain (fun _ _ _ => trivial))

theorem tokenOrigin {plan : List Bundle.Item} {j : State} {creator : Address}
    {d : Bundle.Item} {l : Bundle.Ledger} {nonce}
    (cert : Bundle.Certified creator nonce plan) (dep : Bundle.Deployed creator l plan j)
    (mem : d ∈ plan) (image : d.image = Token.code)
    (post : d.post = Token.Creation.installed creator.val d.target.val (EVM.Deployment.initial d.target.val d.access)) :
    TokenPeers.Origin d.target creator j :=
  ⟨Nat.ne_of_gt (Nat.lt_trans (by decide : 0 < 10) cert.valid.1.1),cert.valid.native mem,
    (dep.installed d mem).trans image,((dep.state d mem).2.trans (congrArg EVM.Storage.State.current post)).trans rfl⟩

end Hence.Market.Replay.Book
