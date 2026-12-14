import FormalEVM.Proof.Bundle.Launch
import FormalEVM.World.ExecutionHistory
import FormalEVM.World.ExecutionStorage
import FormalEVM.World.Fuel

/-! Link by code address, never by storage owner. All supported histories
    include reverted children. The module does not assume that every
    arbitrary runtime is supported by the World interpreter. -/
namespace FormalEVM.Proof.Bundle
open World World.Execution

/-- A rule may inspect the actual child entry journal and frame. In
    particular it can refer to balances, gas, warmed keys and call depth. -/
abbrev Rule := State → Frame → Option Outcome

def Implements (d : Item) (rule : Rule) : Prop :=
  ∀ j f, Calls.precompile f.codeAt = false → j.ledger.code f.codeAt = d.image →
    run j f = rule j f

def pureRule (bill : EVM.Input → EVM.Bill) : Rule :=
  fun j f => some (Pure.expected (bill (Pure.input f)) j f.gas)

def storageRule (d : Item) : Rule := fun j f =>
  observe j f.owner (EVM.Storage.run d.image (Pure.input f) (context j f)
    f.gas (project j f.owner))

variable {d : Item} {ds : List Item} {j : State} {f : Frame} {a : Outcome}
  {p : Process} {t : Call} {sender : Address} {nonce : Nat} {l : Ledger}
  {rule : Rule} {bill : EVM.Input → EVM.Bill}

theorem Implements.pure (cert : ∀ i gas, EVM.run d.image i gas = (bill i).settle gas) :
    Implements d (pureRule bill) :=
  fun _ _ ordinary code => run_pure ordinary code cert

theorem Implements.storage (cert : ∀ i e gas s,
    (EVM.Storage.run d.image i e gas s).1 ≠ .unsupported) :
    Implements d (storageRule d) := by
  intro j f ordinary code
  rw [run_storage ordinary,localRun,code]
  · rfl
  · unfold localRun
    rw [code]
    apply cert

/-- The rule is supplied *after* the execution. It can be any independent
    proof about the exact runtime bytes, including a full World result. -/
def Applies (ds : List Item) (j : State) (f : Frame) (a : Outcome) : Prop :=
  Installed ds j ∧ ∀ d ∈ ds, f.codeAt = d.target →
    ∀ rule, Implements d rule → rule j f = some a

theorem Installed.applies (h : Installed ds j) (exec : Executed j f a) : Applies ds j f a := by
  refine ⟨h,?_⟩
  intro d mem addr rule cert
  have eq := cert j f exec.supported (addr.symm ▸ h d mem)
  obtain ⟨fuel,ran⟩ := exec.ran
  have actual : run j f = some a := by
    rw [run,exec.supported]
    exact (drive_eq j (start j f) (Nat.lt_succ_self _)
      (Nat.lt_of_lt_of_le (Nat.lt_succ_self f.gas) (Nat.le_max_right fuel _))).trans
      (drive_more ran (Nat.le_max_left _ _))
  exact eq.symm.trans actual

theorem Installed.of_code (h : Installed ds j) {k : State}
    (eq : k.ledger.code = j.ledger.code) : Installed ds k := by
  intro d mem
  rw [eq,h d mem]

theorem Installed.entry (h : Installed ds p.journal)
    (began : Calls.beginCall p = .entered t) : Installed ds t.entry := by
  apply h.of_code
  unfold Calls.Ticket.entry Calls.Ledger.transfer
  dsimp only
  rw [(Calls.entered began).touch]
  split <;> rfl

theorem Valid.invoke (h : Valid sender nonce ds) (links : Installed ds p.journal)
    (mem : d ∈ ds) (cert : Implements d rule)
    (began : Calls.beginCall p = .entered t) (addr : t.child.codeAt = d.target) (checkpoint : State) :
    eval checkpoint p =
      (rule t.entry t.child).bind fun a => eval checkpoint (resume t a) := by
  rw [eval_enter began,cert t.entry t.child (addr.symm ▸ h.native mem)
    (addr.symm ▸ links.entry began d mem)]

variable {calls : List Invocation} {receipts : List Outcome} {final : State}

theorem Installed.history (h : Installed ds j) (ran : series calls j = some (receipts,final)) :
    WatchedSeries (Applies ds) calls j receipts final ∧ Installed ds final := by
  have tree : WatchedSeries (Applies ds) calls j receipts final :=
    watchSeries (images := j.ledger.code) (fun eq exec => (h.of_code eq).applies exec) rfl ran
  refine ⟨tree,?_⟩
  clear ran
  induction tree with
  | nil => exact h
  | @cons i rest j a receipts final step _ _ _ ih =>
    apply ih
    have same : (i.enter j).ledger.code = j.ledger.code := by
      unfold Invocation.enter
      split <;> rfl
    exact h.of_code (watchRun (protect := fun _ _ _ => True)
      (fun _ _ => trivial) same step).2.2

/-- A single generated root for activation and all supported histories.
    No premises about child success or gas sufficiency are introduced. -/
structure Certified (sender : Address) (nonce : Nat) (ds : List Item) : Prop where
  valid : Valid sender nonce ds
  deployed : ∀ l, Free l ds → Deployed sender l ds (result l ds)
  lifetime : ∀ l, Free l ds → ∀ calls receipts final,
    series calls (result l ds) = some (receipts,final) →
    WatchedSeries (Applies ds) calls (result l ds) receipts final ∧ Installed ds final

theorem Valid.certify (h : Valid sender nonce ds) : Certified sender nonce ds :=
  ⟨h,fun _ => h.deploy,fun _ free _ _ _ => (h.deploy free).installed.history⟩

end FormalEVM.Proof.Bundle
