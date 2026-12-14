import Pure
import FormalEVM.EVM.Storage

/-!
Projection of EVMLean's Cancun state onto a single storage owner's frame.
The original storage lookup, including newly-created accounts, is delegated to
the reference machine. A negative local refund is compared modulo 2^256.
-/
namespace FormalEVM.Bridge.Slots
open Ethereum (State UInt256 Account)
open FormalEVM.EVM

def env (s : State) : Storage.Env where
  original k := (s.originalStorage s.executionEnv.codeOwner (.ofNat k)).toNat
  self := s.executionEnv.codeOwner.val
  caller := s.executionEnv.source.val
  static := !s.executionEnv.perm

def log (l : Ethereum.LogEntry) : Storage.Log :=
  ⟨l.address.val, l.topics.toList.map UInt256.toNat, l.data.data.toList⟩

def warm (s : State) (k : UInt256) : Bool :=
  s.substate.accessedStorageKeys.contains (s.executionEnv.codeOwner,k)

def Refund (word : UInt256) (amount : Int) : Prop :=
  (word.toNat : Int) = amount % (modulus : Int)

theorem Refund.exact {w : UInt256} {n : Int} (r : Refund w n)
    (lo : 0 ≤ n) (hi : n < modulus) : (w.toNat : Int) = n :=
  r.trans (Int.emod_eq_of_lt lo hi)

structure Mirror (s : State) (st : Storage.State) : Prop where
  existsOwner : ∃ a, s.accountMap.get? s.executionEnv.codeOwner = some a
  current : ∀ k : UInt256, st.current k.toNat =
    ((s.accountMap.get! s.executionEnv.codeOwner).storage.getD k ⟨0⟩).toNat
  accessed : ∀ k : UInt256, st.warm k.toNat = warm s k
  refund : Refund s.substate.refundBalance st.refund
  logs : st.logs = s.substate.logSeries.toList.map log

theorem undo (k : UInt256) : UInt256.ofNat k.toNat = k :=
  (Word.eq_nat _ _).mpr (UInt256.toNat_ofNat_of_lt (Word.fits k))

theorem owner {s : State} {a : Account}
    (h : s.accountMap.get? s.executionEnv.codeOwner = some a) :
    s.accountMap.get! s.executionEnv.codeOwner = a := by
  rw [Std.ExtTreeMap.get?_eq_getElem?] at h
  rw [Std.ExtTreeMap.get!_eq_getElem!, Std.ExtTreeMap.getElem!_eq_get!_getElem?, h]
  rfl

def project (s : State) : Storage.State where
  current k := ((s.accountMap.get! s.executionEnv.codeOwner).storage.getD (.ofNat k) ⟨0⟩).toNat
  warm k := warm s (.ofNat k)
  refund := s.substate.refundBalance.toNat
  logs := s.substate.logSeries.toList.map log

theorem projected {s : State} (h : ∃ a, s.accountMap.get? s.executionEnv.codeOwner = some a) :
    Mirror s (project s) := by
  refine ⟨h, fun k => ?_, fun k => ?_, ?_, rfl⟩
  · simp only [project,undo]
  · simp only [project,undo]
  · exact (Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr (Word.fits _))).symm

theorem readFee {s : State} {st : Storage.State} (h : Mirror s st)
    (k : UInt256) (t : List UInt256) :
    Ethereum.EVM.Csload (k::t) s.substate s.executionEnv = Storage.sloadCost (st.warm k.toNat) := by
  rw [h.accessed]
  rfl

private theorem fee (w : Bool) (v₀ v v' : UInt256) :
    (if w then 0 else GasConstants.Gcoldsload) +
    (if v = v' || v₀ ≠ v then GasConstants.Gwarmaccess else
     if v ≠ v' && v₀ = v && v₀ = ⟨0⟩ then GasConstants.Gsset else GasConstants.Gsreset) =
    Storage.sstoreCost w v₀.toNat v.toNat v'.toNat := by
  simp only [Storage.sstoreCost, GasConstants.Gcoldsload, GasConstants.Gwarmaccess,
    GasConstants.Gsset, GasConstants.Gsreset, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq, ne_eq, Word.eq_nat, Word.z_nat]
  split_ifs <;> omega

theorem writeFee {s : State} {st : Storage.State} (h : Mirror s st) {k v : UInt256}
    {t : List UInt256} (stack : s.machineState.stack = k::v::t) :
    Ethereum.EVM.Csstore s = Storage.sstoreCost (st.warm k.toNat)
      ((env s).original k.toNat) (st.current k.toNat) v.toNat := by
  rw [h.accessed,h.current]
  simp only [Ethereum.EVM.Csstore, stack, env, undo]
  exact fee _ _ _ _

/-- The signed delta as written in EVMLean's SSTORE reduction theorem. -/
def adjustment (v₀ v v' : UInt256) : Int :=
  let c : Int :=
    if v₀ ≠ .ofNat 0 && v = .ofNat 0 then - GasConstants.Rsclear else
    if v₀ ≠ .ofNat 0 && v' = .ofNat 0 then GasConstants.Rsclear else 0
  let r : Int :=
    if v₀ = v' && v₀ = .ofNat 0 then GasConstants.Gsset - GasConstants.Gwarmaccess else
    if v₀ = v' && v₀ ≠ .ofNat 0 then GasConstants.Gsreset - GasConstants.Gwarmaccess else 0
  if v ≠ v' && v₀ = v && v' = .ofNat 0 then GasConstants.Rsclear else
  if v ≠ v' && v₀ ≠ v then c + r else 0

theorem delta (o c v : UInt256) :
    adjustment o c v = Storage.refundDelta o.toNat c.toNat v.toNat := by
  simp only [adjustment, Storage.refundDelta, GasConstants.Rsclear, GasConstants.Gwarmaccess,
    GasConstants.Gsset, GasConstants.Gsreset, Bool.and_eq_true, decide_eq_true_eq,
    ne_eq, Word.eq_nat, show (UInt256.ofNat 0).toNat = 0 from rfl]
  split_ifs <;> omega

def adjust (w : UInt256) (d : Int) : UInt256 :=
  match d with
  | .ofNat n => w + .ofNat n
  | .negSucc n => w - .ofNat n - ⟨1⟩

theorem Refund.adjusted {w : UInt256} {n : Int} (h : Refund w n) (d : Int) :
    Refund (adjust w d) (n + d) := by
  have wf := Word.fits w
  unfold Refund modulus at *
  cases d <;> simp only [adjust,Word.add,Word.sub,Int.ofNat_eq_natCast,
    show ∀ a, (UInt256.ofNat a).toNat = a % modulus from fun _ => rfl,
    show (⟨1⟩ : UInt256).toNat = 1 from rfl,modulus] <;> omega

end FormalEVM.Bridge.Slots
