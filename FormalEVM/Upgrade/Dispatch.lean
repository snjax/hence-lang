import FormalEVM.Upgrade.Paths
import FormalEVM.World.Examples.Quota
import FormalEVM.Proof.Arithmetic

/-! Checked dispatch for the two preinstalled versions of Quota.
    All calls are nonpayable. The decoder accepts surplus bytes and rejects
    short calldata, dirty address words, and unknown selectors. -/
namespace FormalEVM.Upgrade
open EVM World.Examples.Quota
set_option maxRecDepth 5000

inductive Method where
  | setLimit | upgrade | consume | available
  deriving DecidableEq, Repr

structure Header where
  index : Nat
  sig : Nat
  pc : Nat
  gas : Nat

def header : Method → Header
  | .setLimit => ⟨0,920339381,169,109⟩
  | .upgrade => ⟨1,3579758231,97,98⟩
  | .consume => ⟨2,1212101035,53,122⟩
  | .available => ⟨3,269060821,131,90⟩

def method (m : Method) := protocol.methods[(header m).index]'(by cases m <;> decide +kernel)

theorem complete :
    [Method.setLimit,.upgrade,.consume,.available].map method = protocol.methods := by rfl

theorem binding (m : Method) :
    (header m).sig = methodID (method m).toSignature.canonical := by
  cases m <;> decide +kernel

def arg (i : Input) (n : Nat) := read 32 (i.data.drop (4+32*n))

def args (m : Method) (i : Input) := (List.range (method m).inputs.length).map (arg i)

/-- The source-level static ABI, independent of the bytecode's branch order. -/
def Matches (m : Method) (i : Input) : Prop :=
  i.value = 0 ∧ 4 + 32 * (method m).inputs.length ≤ i.data.length ∧
  read 4 i.data = methodID (method m).toSignature.canonical ∧
  (method m).toSignature.accepts (args m i) = true

inductive Route where
  | ok (m : Method)
  | invalid (fee : Nat)
  deriving DecidableEq, Repr

def dispatch (i : Input) : Route :=
  if i.value = 0 then
    if 269060821 = read 4 i.data then
      if 36 ≤ i.data.length ∧ arg i 0 < 2^160 then .ok .available else .invalid 90
    else if 920339381 = read 4 i.data then
      if arg i 0 < 2^160 ∧ 68 ≤ i.data.length then .ok .setLimit else .invalid 109
    else if 3579758231 = read 4 i.data then .ok .upgrade
    else if 36 ≤ i.data.length ∧ 1212101035 = read 4 i.data then .ok .consume
    else .invalid 122
  else .invalid 15

/-- A zero-padded four-byte selector can only be short if it ends in zero. -/
theorem fullSelector {i : Input} {sig : Nat} (nz : sig % 256 ≠ 0)
    (hit : sig = read 4 i.data) : 4 ≤ i.data.length := by
  apply Nat.le_of_not_gt
  intro h
  have short : i.data.drop 3 = [] := List.drop_eq_nil_of_le (by omega)
  change sig = read (3+1) i.data at hit
  rw [read_split,short,show read 1 [] = 0 from rfl] at hit
  apply nz
  rw [hit]
  simp

theorem arg_lt (i : Input) (n : Nat) : arg i n < 2^256 := read_lt 32 _

theorem dispatch_iff (m : Method) (i : Input) : dispatch i = .ok m ↔ Matches m i := by
  unfold Matches
  rw [← binding]
  have long := fullSelector (i:=i) (sig:=3579758231) (by decide)
  have h := arg_lt i 0
  have j := arg_lt i 1
  cases m <;> simp [dispatch,method,header,protocol,DSL.Examples.Quota,args,
    DSL.Signature.accepts, DSL.Ty.fits,List.range_succ] <;> grind

theorem unique {m n : Method} {i : Input} (a : Matches m i) (b : Matches n i) : m = n :=
  Route.ok.inj (((dispatch_iff m i).mpr a).symm.trans ((dispatch_iff n i).mpr b))

theorem invalid_iff (i : Input) :
    (∃ fee, dispatch i = .invalid fee) ↔ ∀ m, ¬Matches m i := by
  simp only [← dispatch_iff]
  cases dispatch i <;> simp

def body (i : Input) (m : Method) : Frame :=
  ⟨(header m).pc, if m = .upgrade then [1] else if m = .available then [arg i 0] else [],[]⟩

def Located (i : Input) (e : Storage.Env) (s : Storage.State) : Route → Prop
  | .ok m => Storage.Plain code i e {} s (header m).gas (body i m) s
  | .invalid fee => ∃ stk : List Nat, stk.length ≤ 2 ∧
      Storage.Plain code i e {} s fee ⟨reject,stk,[]⟩ s

private theorem addressCheck (i : Input) (n : Nat) :
    ((read 32 (i.data.drop 4) >>> 160) ||| flag (i.data.length < n)) = 0 ↔
    arg i 0 < 2^160 ∧ n ≤ i.data.length := by
  simp [arg, Nat.or_eq_zero_iff, Proof.flag_zero,
    Nat.shiftRight_eq_div_pow, Nat.div_eq_zero_iff]

theorem locate (i : Input) (e : Storage.Env) (s : Storage.State) :
    Located i e s (dispatch i) := by
  have p := Paths.nonpayable i e s
  unfold dispatch
  split
  case isFalse bad => rw [ite_eq_right bad] at p; exact ⟨[],by decide,p⟩
  rename_i ok
  rw [ite_eq_left ok] at p
  have r := Storage.join p (Paths.routeRead i e s)
  rw [List.drop_zero,selector,show read 4 (code.drop 11) = 269060821 by decide +kernel] at r
  split
  next ok =>
    rw [ite_eq_left ok] at r
    have t := Storage.join r (Paths.readEntry _ _ _ _)
    simp only [Nat.or_eq_zero_iff,Proof.flag_zero,Nat.not_lt,
      Nat.shiftRight_eq_div_pow,Nat.div_eq_zero_iff,show ¬(2:Nat)^160 = 0 by decide,
      false_or,show read 32 (i.data.drop 4) = arg i 0 from rfl] at t
    split
    next ok => rw [ite_eq_left ok] at t; exact t
    next bad => rw [ite_eq_right bad] at t; exact ⟨[_],by simp,t⟩
  rename_i bad
  rw [ite_eq_right bad] at r
  have u := Storage.join r (Paths.routeLimit i e s _)
  rw [show read 4 (code.drop 21) = 920339381 by decide +kernel] at u
  split
  next ok =>
    rw [ite_eq_left ok] at u
    have t := Storage.join u (Paths.limitEntry _ _ _ _)
    simp only [addressCheck] at t
    split
    next ok => rw [ite_eq_left ok] at t; exact t
    next bad => rw [ite_eq_right bad] at t; exact ⟨[],by decide,t⟩
  rename_i bad
  rw [ite_eq_right bad] at u
  have q := Storage.join u (Paths.routeSwitch i e s _)
  rw [show read 4 (code.drop 31) = 3579758231 by decide +kernel] at q
  split
  next ok =>
    rw [ite_eq_left ok] at q
    exact Storage.join q (Paths.switchEntry _ _ _ _)
  rename_i bad
  rw [ite_eq_right bad] at q
  have v := Storage.join q (Paths.routeSpend i e s _)
  rw [show read 4 (code.drop 40) = 1212101035 by decide +kernel] at v
  simp only [Nat.or_eq_zero_iff,Proof.flag_zero,Nat.not_lt,Proof.xor_zero] at v
  split
  next ok => rw [ite_eq_left ok] at v; exact v
  next bad => rw [ite_eq_right bad] at v; exact ⟨[],by decide,v⟩

theorem located {i : Input} {m : Method} (e : Storage.Env) (s : Storage.State)
    (h : Matches m i) : Storage.Plain code i e {} s (header m).gas (body i m) s := by
  have p := locate i e s
  rw [(dispatch_iff _ _).mpr h] at p
  exact p

end FormalEVM.Upgrade
