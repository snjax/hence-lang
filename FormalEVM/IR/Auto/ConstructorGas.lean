import FormalEVM.IR.Auto.Parameter
import FormalEVM.IR.Auto.Batch
import FormalEVM.Proof.Fees

/-! Upper bounds for Auto creation with symbolic ABI arguments. The receipt
still comes from the compiled image's exact classification theorem. These
rules discharge the price obligations independently of the argument values. -/
namespace FormalEVM.IR.Auto
open EVM Region

namespace Budget

def Below (rt : Bytes) (limit : Nat) (out : Deployment.Receipt) : Prop :=
  (∃ s paid, paid ≤ limit ∧ out = .created rt s paid) ∨
  (∃ paid, paid ≤ limit ∧ out = .reverted [] paid)

variable {gas limit base paid : Nat} {rt : Bytes} {s : Storage.State}

theorem install (canPay : limit ≤ gas) (intr : base ≤ limit) (cost : paid ≤ limit) :
    Below rt limit (Deployment.install gas base paid rt s) :=
  .inl ⟨s, paid, cost, by
    simp [Deployment.install, Nat.not_lt.mpr (Nat.le_trans intr canPay), Nat.not_lt.mpr (Nat.le_trans cost canPay)]⟩

theorem reject (canPay : limit ≤ gas) (intr : base ≤ limit) (cost : paid ≤ limit) :
    Below rt limit (Deployment.reject gas base paid []) :=
  .inr ⟨paid, cost, by
    simp [Deployment.reject, Nat.not_lt.mpr (Nat.le_trans intr canPay), Nat.not_lt.mpr (Nat.le_trans cost canPay)]⟩

def intrinsic (init : Bytes) (arity : Nat) : Nat :=
  53000 + 2 * words (init.length + 32 * arity) +
    init.foldl (fun acc b => acc + if b = 0 then 4 else 16) 0 + 16 * (32 * arity)

private theorem extra (data : Bytes) (start : Nat) :
    data.foldl (fun acc b => acc + if b = 0 then 4 else 16) start ≤ start + 16 * data.length := by
  induction data generalizing start with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.length_cons]
    specialize ih (start + if x = 0 then 4 else 16)
    by_cases h : x = 0 <;> simp only [h, ↓reduceIte] at ih ⊢ <;> omega

theorem bound (init : Bytes) {data : Bytes} {arity : Nat} (len : data.length = 32 * arity) :
    Deployment.base (init ++ data) ≤ intrinsic init arity := by
  unfold Deployment.base intrinsic
  rw [List.length_append, List.foldl_append, ← len]
  have h := extra data (init.foldl (fun acc b => acc + if b = 0 then 4 else 16) 0)
  omega

theorem store (s : Storage.State) (key value : Nat) :
    price s {} key value ≤ 22100 := Storage.writeBound s {} key value

end Budget

/-- Includes intrinsic and code deposit costs. All suffixes of the declared
width are covered, including those rejected before the first write. -/
def ConstructorGas (init rt : Bytes) (arity cap : Nat) : Prop :=
  ∀ (data : Bytes) (sender addr gas : Nat) (access : Deployment.AccessList),
    sender < 2^160 → data.length = 32 * arity → cap + Deployment.accessFee access ≤ gas →
      Budget.Below rt (cap + Deployment.accessFee access)
        (Deployment.run (init ++ data) sender addr 0 gas access)

def Parameter.cap (init rt : Bytes) (bits : Nat) :=
  Budget.intrinsic init 1 + (26 + loadFee rt.length + guardFee bits + 3 + 22100 + 2) +
    Deployment.deposit rt

theorem Parameterized.creationGas {raw d entry l key bits init rt k}
    (v : Parameterized raw d entry l key bits init rt)
    (eq : Parameter.cap init rt bits = k) : ConstructorGas init rt 1 k := by
  subst k
  intro data sender addr gas access _ len gasok
  rw [v.creation]
  have size : (init ++ data).length ≤ 49152 := by rw [List.length_append, len]; exact v.size
  have base := Budget.bound init len
  change data.length = 32 at len
  simp only [Parameter.receipt, Nat.not_lt.mpr size, len, and_self, ↓reduceIte]
  unfold Parameter.cap at *
  split
  · apply Budget.install gasok (by omega)
    have h := Budget.store (Deployment.initial addr access) key (EVM.read 32 data)
    unfold Parameter.spent
    omega
  · apply Budget.reject gasok <;> omega

namespace Batch
open Proof.Inventory.Boot

def guardCap : List DSL.Ty → Nat
  | [] => 0
  | .address :: ts => 25 + guardCap ts
  | _ :: ts => guardCap ts

def pairCap : Pairwise.Pairs → Nat
  | [] => 0
  | (a,b) :: rest => a.fee + b.fee + 16 + pairCap rest

def fixedCap : List Binding → Nat
  | [] => 0
  | b :: rest => b.src.fee + pushFee b.key + 22100 + fixedCap rest

def fieldCap (fixed : List Binding) : List FieldBinding → Nat
  | [] => fixedCap fixed
  | b :: rest =>
    b.src.fee + Credits.pay b.owner b.prior + 9 + b.owner.fee + 3 + 22100 + fieldCap fixed rest

def cap (init rt : Bytes) (ts : List DSL.Ty) (bs : Schedule) :=
  Budget.intrinsic init ts.length + (29 + loadFee (rt.length + 32*ts.length) +
    guardCap ts + pairCap bs.distinct + fieldCap bs.fixed bs.fields + 5) + Deployment.deposit rt

theorem guardsBound (ts : List DSL.Ty) (args : List Nat) : checks ts args ≤ guardCap ts := by
  induction ts generalizing args with
  | nil => simp [checks, guardCap]
  | cons t ts ih =>
    cases args with
    | nil => cases t <;> simp [checks]
    | cons x xs =>
      specialize ih xs
      cases t <;> simp [checks, guardCap, ih]
      split <;> omega

theorem pairsBound (sender : Nat) (args : List Nat) (ps : Pairwise.Pairs) :
    Pairwise.checks sender args ps ≤ pairCap ps := by
  induction ps with
  | nil => exact Nat.le_refl 0
  | cons p ps ih =>
    rcases p with ⟨a,b⟩
    simp only [Pairwise.checks, pairCap]
    split <;> omega

theorem fixedBound (sender : Nat) (args : List Nat) (bs : List Binding) (s : Storage.State) :
    paid sender args bs s ≤ fixedCap bs := by
  induction bs generalizing s with
  | nil => exact Nat.le_refl 0
  | cons b bs ih =>
    simp only [paid, fixedCap]
    exact Nat.add_le_add (Nat.add_le_add_left (Budget.store ..) _) (ih _)

theorem fieldsBound (sender : Nat) (args : List Nat) (fixed : List Binding)
    (bs : List FieldBinding) (s : Storage.State) :
    Schedule.pay sender args fixed bs s ≤ fieldCap fixed bs := by
  induction bs generalizing s with
  | nil => exact fixedBound sender args fixed s
  | cons b bs ih =>
    simp only [Schedule.pay, fieldCap]
    exact Nat.add_le_add (Nat.add_le_add_left (Budget.store ..) _) (ih _)

end Batch

theorem Constructed.creationGas {raw d entry l bs init rt k}
    (v : Constructed raw d entry l bs init rt)
    (eq : Batch.cap init rt entry.inputs bs = k) :
    ConstructorGas init rt entry.inputs.length k := by
  subst k
  intro data sender addr gas access valid len gasok
  rw [v.creation _ _ _ _ _ _ valid]
  have size : (init ++ data).length ≤ 49152 := by rw [List.length_append, len]; exact v.size
  have base := Budget.bound init len
  let args := Batch.decode entry.inputs.length data
  have guards := Batch.guardsBound entry.inputs args
  have pairs := Batch.pairsBound sender args bs.distinct
  have fields := Batch.fieldsBound sender args bs.fixed bs.fields (Deployment.initial addr access)
  dsimp only [args] at guards pairs fields
  simp only [Batch.receipt, Nat.not_lt.mpr size, len, and_self, ↓reduceIte]
  unfold Batch.cap at *
  split
  · split
    · apply Budget.install gasok (by omega)
      unfold Batch.cost
      omega
    · apply Budget.reject gasok <;> omega
  · apply Budget.reject gasok <;> omega

end FormalEVM.IR.Auto
