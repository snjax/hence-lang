import amm.Verified
import UniswapV1
namespace AMM.V1
open UniswapV1 (Holder)
open Dispatch (M flag)
set_option maxRecDepth 14000
set_option maxHeartbeats 1600000

def index (e : Frame) (a : Holder) := balanceSlot e a.owner.val
def ledger (e : Frame) (s : Store) (a : Holder) := s (index e a)

private theorem subtract {a n : Nat} (ok : n ≤ a) (fit : a < M) :
    sub a n = a-n := by
  unfold sub
  rw [show M+a-n=M+(a-n) by omega,Nat.add_mod_left,Nat.mod_eq_of_lt (by omega)]

private theorem distinct (a b : Holder) (h : a ≠ b) : sub a.owner.val b.owner.val ≠ 0 := by
  have u := a.owner.isLt
  have v := b.owner.isLt
  have ne : a.owner.val ≠ b.owner.val := by
    intro eq
    apply h
    exact congrArg Holder.mk (Fin.ext eq)
  unfold sub M
  by_cases le : b.owner.val ≤ a.owner.val
  · rw [show 2^256+a.owner.val-b.owner.val=2^256+(a.owner.val-b.owner.val) by omega,
      Nat.add_mod_left,Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [Nat.mod_eq_of_lt (by omega)]
    omega

def balancesAfter (e : Frame) (s : Store) (a b : Holder) (n : Nat) : Store :=
  if a = b then s else
  put (put s (index e a) (ledger e s a - n)) (index e b) (ledger e s b + n)

theorem lpEffects (e : Frame) (s : Store) (a b : Holder) (n : Nat)
    (keys : Function.Injective (index e)) (funded : n ≤ ledger e s a) :
    Protocol.Equations (UniswapV1.transfer a b n) (ledger e s)
      (ledger e (balancesAfter e s a b n)) := by
  intro k
  simp only [UniswapV1.transfer,Protocol.equation]
  unfold ledger at funded
  by_cases same : a = b
  · subst b
    by_cases h : k = a
    · subst k
      simp [balancesAfter,Protocol.Equation.holds,ledger,funded]
    · simp [balancesAfter,Protocol.Equation.holds,h]
  · by_cases src : k = a
    · subst k
      simp [balancesAfter,Protocol.Equation.holds,ledger,put,same,keys.eq_iff,
        funded,Nat.sub_add_cancel]
    · by_cases dst : k = b
      · subst k
        simp [balancesAfter,Protocol.Equation.holds,ledger,put,src,same]
      · simp [balancesAfter,Protocol.Equation.holds,ledger,put,src,dst,same,keys.eq_iff]

theorem moveExact (e : Frame) (s : Store) (a b : Holder) (n : Nat) (finish : Store → Log → Result)
    (keys : Function.Injective (index e)) (live : e.static = false)
    (word : ledger e s a < M) (funded : n ≤ ledger e s a)
    (fit : a ≠ b → ledger e s b + n < M) :
    move e s a.owner.val b.owner.val n finish =
      finish (balancesAfter e s a b n) ⟨[code.transferTopic,a.owner.val,b.owner.val],[n]⟩ := by
  change s (balanceSlot e a.owner.val) < M at word
  change n ≤ s (balanceSlot e a.owner.val) at funded
  by_cases same : a = b
  · subst b
    have zero : sub a.owner.val a.owner.val = 0 := by simp [sub]
    simp [move,zero,write,live,reject,branch,flag,balancesAfter,Nat.not_lt.mpr funded]
  · have key : balanceSlot e b.owner.val ≠ balanceSlot e a.owner.val := fun h => same (keys h.symm)
    have bound : s (balanceSlot e b.owner.val)+n < M := fit same
    simp [move,distinct a b same,write,live,reject,branch,flag,balancesAfter,same,
      ledger,index,put,key,subtract funded word,Nat.not_lt.mpr funded,add,Nat.mod_eq_of_lt bound]

theorem lpTransfer (e : Frame) (s m : Store) (a b : Holder) (n : Nat)
    (h : accepts ABI.V1.transfer e.d) (caller : e.caller = a.owner.val)
    (destination : e.d.load 4 = b.owner.val) (amount : e.d.load 36 = n)
    (keys : Function.Injective (index e)) (live : e.static = false)
    (word : ledger e s a < M) (funded : n ≤ ledger e s a)
    (fit : a ≠ b → ledger e s b + n < M) :
    ∃ t, executeCall e s m = .ok t [1] [⟨[transferTopic,a.owner.val,b.owner.val],[n]⟩] ∧
      Protocol.Equations (UniswapV1.transfer a b n) (ledger e s) (ledger e t) := by
  refine ⟨balancesAfter e s a b n,?_,lpEffects e s a b n keys funded⟩
  have clean : b.owner.val >>> 160 = 0 := by
    rw [Nat.shiftRight_eq_div_pow]
    exact Nat.div_eq_of_lt b.owner.isLt
  rw [pc0_transfer e s m h,caller,destination,amount,clean,moveExact e s a b n _ keys live word funded fit,copiedTopic]
  rfl

#print axioms lpEffects
#print axioms lpTransfer
def pairIndex (e : Frame) (p : Holder × Holder) := limitSlot e p.1.owner.val p.2.owner.val
def limits (e : Frame) (s : Store) (p : Holder × Holder) := s (pairIndex e p)

-- Only compare allowance keys observed in the history. An injection from
-- all 320-bit pairs into the EVM's 256-bit storage space would be impossible.
structure Layout (e : Frame) where
  seen : Holder × Holder → Prop
  balances : Function.Injective (index e)
  allowances : ∀ {p q}, seen p → seen q → pairIndex e p = pairIndex e q → p = q
  separate : ∀ {p}, seen p → ∀ a, pairIndex e p ≠ index e a

def observes {e : Frame} (keys : Layout e) (cs : List (Protocol.Change (Holder × Holder))) (s t : Store) :=
  ∀ k, keys.seen k → (Protocol.equation k cs).holds (limits e s k) (limits e t k)

private theorem addr (a : Holder) : a.owner.val >>> 160 = 0 := by
  rw [Nat.shiftRight_eq_div_pow]
  exact Nat.div_eq_of_lt a.owner.isLt

theorem lpApprove (e : Frame) (s m : Store) (a c : Holder) (n : Nat)
    (h : accepts ABI.V1.approve e.d) (caller : e.caller = a.owner.val)
    (spender : e.d.load 4 = c.owner.val) (amount : e.d.load 36 = n)
    (keys : Layout e) (tracked : keys.seen (a,c)) (live : e.static = false) :
    ∃ t, executeCall e s m = .ok t [1] [⟨[approvalTopic,a.owner.val,c.owner.val],[n]⟩] ∧
      ledger e t = ledger e s ∧
      observes keys (UniswapV1.approve a c n) s t := by
  refine ⟨put s (pairIndex e (a,c)) n,?_,?_,?_⟩
  · rw [pc0_approve e s m h,caller,spender,amount,addr]
    simp [write,live,branch,reject,pairIndex]
  · funext k
    simp [ledger,put,Ne.symm (keys.separate tracked k)]
  · intro k hk
    by_cases eq : k = (a,c)
    · subst k
      simp [UniswapV1.approve,Protocol.equation,Protocol.Equation.holds,limits,put]
    · have ne : pairIndex e k ≠ pairIndex e (a,c) := fun h => eq (keys.allowances hk tracked h)
      simp only [UniswapV1.approve,Protocol.equation,eq,ite_false]
      simp [Protocol.Equation.holds,limits,put,ne]

private theorem keepLimits (e : Frame) (s : Store) (a b : Holder) (n : Nat) (keys : Layout e) :
    ∀ k, keys.seen k → limits e (balancesAfter e s a b n) k = limits e s k := by
  intro k hk
  unfold balancesAfter
  split
  · rfl
  · simp [limits,put,keys.separate hk]

theorem lpDelegated (e : Frame) (s m : Store) (a b c : Holder) (n : Nat)
    (h : accepts ABI.V1.transferFrom e.d) (caller : e.caller = c.owner.val)
    (source : e.d.load 4 = a.owner.val) (destination : e.d.load 36 = b.owner.val)
    (amount : e.d.load 68 = n) (keys : Layout e) (tracked : keys.seen (a,c)) (live : e.static = false)
    (word : ledger e s a < M) (funded : n ≤ ledger e s a)
    (fit : a ≠ b → ledger e s b + n < M) (bound : limits e s (a,c) < M)
    (permitted : n ≤ limits e s (a,c)) :
    ∃ t, executeCall e s m = .ok t [1] [⟨[transferTopic,a.owner.val,b.owner.val],[n]⟩] ∧
      Protocol.Equations (UniswapV1.transfer a b n) (ledger e s) (ledger e t) ∧
      observes keys (UniswapV1.spend a c n) s t := by
  let t := balancesAfter e s a b n
  let slot := pairIndex e (a,c)
  have same : ∀ k, keys.seen k → limits e t k = limits e s k := keepLimits e s a b n keys
  refine ⟨put t slot (limits e s (a,c) - n),?_,?_,?_⟩
  · rw [pc0_transferFrom e s m h,source,destination,amount,addr,addr,
      moveExact e s a b n _ keys.balances live word funded fit,copiedTopic]
    unfold spend
    rw [caller]
    change reject 0 (reject 0 (reject (flag (limits e t (a,c) < n))
      (write e (.ok (put t slot (sub (limits e t (a,c)) n)) [1] [_])))) = _
    rw [same _ tracked,subtract permitted bound]
    simp [reject,branch,flag,live,write,Nat.not_lt.mpr permitted]
  · have keep : ledger e (put t slot (limits e s (a,c)-n)) = ledger e t := by
      funext k
      simp [ledger,put,slot,Ne.symm (keys.separate tracked k)]
    rw [keep]
    exact lpEffects e s a b n keys.balances funded
  · intro k hk
    by_cases eq : k = (a,c)
    · subst k
      simp [UniswapV1.spend,Protocol.equation,Protocol.Equation.holds,limits,slot,put]
      exact ⟨permitted,Nat.sub_add_cancel permitted⟩
    · have ne : pairIndex e k ≠ slot := fun h => eq (keys.allowances hk tracked h)
      simp only [UniswapV1.spend,Protocol.equation,eq,ite_false]
      have keep : limits e (put t slot (limits e s (a,c) - n)) k = limits e s k := by
        change put t slot _ _ = _
        rw [put,ite_eq_right ne]
        exact same k hk
      simp [Protocol.Equation.holds,keep]

theorem insufficient (e : Frame) (s m : Store)
    (h : accepts ABI.V1.transfer e.d) (short : s (balanceSlot e e.caller) < e.d.load 36) :
    executeCall e s m = .revert := by
  rw [pc0_transfer e s m h]
  simp [move, reject, branch, flag, short]

theorem insufficientLimit (e : Frame) (s m : Store) (a b c : Holder) (n : Nat)
    (h : accepts ABI.V1.transferFrom e.d) (caller : e.caller = c.owner.val)
    (source : e.d.load 4 = a.owner.val) (destination : e.d.load 36 = b.owner.val)
    (amount : e.d.load 68 = n) (keys : Layout e) (tracked : keys.seen (a,c)) (live : e.static = false)
    (word : ledger e s a < M) (funded : n ≤ ledger e s a)
    (fit : a ≠ b → ledger e s b + n < M) (short : limits e s (a,c) < n) :
    executeCall e s m = .revert := by
  rw [pc0_transferFrom e s m h,source,destination,amount,addr,addr,
      moveExact e s a b n _ keys.balances live word funded fit]
  have lt : limits e (balancesAfter e s a b n) (a,c) < n := by
    rw [keepLimits e s a b n keys _ tracked]
    exact short
  unfold limits pairIndex at lt
  simp [spend, caller, reject, branch, flag, lt]

#print axioms lpApprove
#print axioms lpDelegated
end AMM.V1
