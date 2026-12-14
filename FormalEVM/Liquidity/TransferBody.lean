import FormalEVM.Liquidity.TransferPaths
import FormalEVM.Liquidity.Layout
import FormalEVM.Proof.Arithmetic
import FormalEVM.DSL.Examples.LiquidityLP

namespace FormalEVM.Liquidity.LP
open EVM
set_option maxRecDepth 12000
set_option maxHeartbeats 800000

def topic := keccak "Transfer(address,address,uint256)".toUTF8.toList

theorem topicCode : read 32 (code.drop 413) = topic := by decide +kernel

def record (s : Storage.State) (e : Storage.Env) (dst n : Nat) : Storage.State :=
  {s with logs := s.logs ++ [⟨e.self,[topic,e.caller,dst],write 32 n⟩]}

/-- A transfer of zero does not even warm an LP slot. A positive transfer
    to self reads the balance, but no SSTORE executes on that path. -/
def post (st : Storage.State) (e : Storage.Env) (dst n : Nat) : Storage.State :=
  record (if n = 0 then st else if e.caller = dst then st.touch (slotOf e.caller)
          else moved st e e.caller dst n) e dst n

inductive Result where
  | commit (st : Storage.State)
  | reject
  | fault

inductive Ends (i : Input) (e : Storage.Env) (a : Frame) (s : Storage.State) : Result → Prop
  | success {cost need b t} (path : Storage.Path code i e a s cost need b t)
      (stop : Storage.step code i e b t = .halt 0 false (write 32 1)) : Ends i e a s (.commit t)
  | refused {cost b t} (path : Storage.Plain code i e a s cost b t)
      (stop : Storage.step code i e b t = .halt 0 true []) : Ends i e a s .reject
  | exception {cost need b t} (path : Storage.Path code i e a s cost need b t)
      (stop : Storage.step code i e b t = .exception) : Ends i e a s .fault

variable {i : Input} {e : Storage.Env} {a b : Frame} {st t : Storage.State}
  {cost need dst n : Nat} {exit : Result}

theorem Ends.before (h : Ends i e b t exit) (p : Storage.Path code i e a st cost need b t)
    (same : exit = .reject → need = cost := by exact fun _ => rfl) :
    Ends i e a st exit := by
  cases h with
  | success q stop => exact .success (p.trans q) stop
  | refused q stop =>
    rw [same rfl] at p
    exact .refused (Storage.join p q) stop
  | exception q stop => exact .exception (p.trans q) stop

private theorem refuse (stack : List Nat) (small : stack.length ≤ 1022) :
    Ends i e ⟨58,stack,[]⟩ st .reject := by
  have h : Storage.Plain code i e ⟨58,stack,[]⟩ st 5 ⟨61,0::0::stack,[]⟩ st := by
    refine Storage.first (g := 1) (b := ⟨59,stack,[]⟩) (t := st) rfl (by simp; omega) ?_
    refine Storage.first (g := 2) (b := ⟨60,0::stack,[]⟩) (t := st) rfl (by simp; omega) ?_
    exact Storage.one rfl (by simp; omega)
  exact .refused h rfl

private def logged (e : Storage.Env) (tail : List Nat) (dst n : Nat) : Frame :=
  ⟨448,0::32::topic::e.caller::dst::tail,write 32 n⟩

private theorem event (tail : List Nat) (small : tail.length ≤ 1024)
    (out : Storage.Plain code i e ⟨449,tail,write 32 n⟩ (record st e dst n) 13
      ⟨456,0::32::tail,write 32 1⟩ (record st e dst n)) :
    Ends i e (logged e tail dst n) st
      (if e.static then .fault else .commit (record st e dst n)) := by
  split
  · next ro =>
    refine .exception (.refl _ _) ?_
    change Storage.extra 0xa3 e (logged e tail dst n) st = _
    simp [logged,Storage.extra,ro]
  next rw =>
    have log : Storage.Plain code i e (logged e tail dst n) st 1756
        ⟨449,tail,write 32 n⟩ (record st e dst n) := by
      apply Storage.one _ ⟨by decide,small⟩
      change Storage.extra 0xa3 e (logged e tail dst n) st = _
      have unpaid : expand (write 32 n) 0 32 = 0 := by simp [expand]
      have mem : Storage.extend (write 32 n) 0 32 = write 32 n := by simp [Storage.extend]
      simp [Storage.extra,logged,rw,unpaid,mem,record,slice]
      <;> rfl
    refine .success (Storage.join log out) (Storage.step_halt ?_)
    change Action.halt (expand (write 32 1) 0 32) false (slice (write 32 1) 0 32) = _
    simp [expand,slice,List.take_of_length_le]

private theorem done (h : read 32 (i.data.drop 4) = dst) :
    Ends i e ⟨405,[n,dst],[]⟩ st
      (if e.static then .fault else .commit (record st e dst n)) := by
  have p := emit i e st n dst
  rw [h,topicCode] at p
  exact (event [dst] (by simp) (reply i e _ dst n)).before p

private theorem doneSelf (h : read 32 (i.data.drop 4) = dst) (k funds : Nat) :
    Ends i e ⟨405,[n,k,funds,dst],[]⟩ st
      (if e.static then .fault else .commit (record st e dst n)) := by
  have p := emitSelf i e st n k funds dst
  rw [h,topicCode] at p
  exact (event [k,funds,dst] (by simp) (replySelf i e _ k funds dst n)).before p

private theorem store_touch (st : Storage.State) (e : Storage.Env) (k v : Nat) :
    (st.touch k).store e k v = st.store e k v := by
  simp [Storage.State.store,Storage.State.touch]

private theorem moveBalances (hd : read 32 (i.data.drop 4) = dst) (clean : dst < 2^160)
    (diff : e.caller ≠ dst) (funds : n ≤ st.current (slotOf e.caller))
    (srcSmall : st.current (slotOf e.caller) < modulus)
    (dstSmall : st.current (slotOf dst) + n < modulus) :
    Ends i e ⟨390,[n,slotOf e.caller,st.current (slotOf e.caller),dst],[]⟩
      (st.touch (slotOf e.caller))
      (if e.static then .fault else .commit (record (moved st e e.caller dst n) e dst n)) := by
  let k := slotOf e.caller
  let x := st.current k
  have p := debit i e (st.touch k) n k x dst
  have sub : (x + modulus - n) % modulus = x - n := by
    rw [show x + modulus - n = (x - n) + modulus by change n ≤ x at funds; omega,
      Nat.add_mod_right,Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le x n) srcSmall)]
  rw [sub] at p
  refine Ends.before ?_ p
  cases ro : e.static with
  | true => exact .exception (.refl _ _) (Storage.staticWrite rfl ro)
  | false =>
    refine Ends.before ?_ (Storage.writeStep rfl ro (by simp)) (fun h => nomatch h)
    rw [store_touch]
    let mid := st.store e k (x-n)
    have path := destination i e mid n dst
    rw [key dst clean] at path
    refine Ends.before ?_ path
    refine Ends.before ?_ (Storage.loadStep rfl (by simp))
    have q := credit i e (mid.touch (slotOf dst)) (mid.current (slotOf dst)) (slotOf dst) n dst
    have fits : mid.current (slotOf dst) + n < modulus := by
      have neq : slotOf dst ≠ k := fun h => diff (separate.mp h.symm)
      rw [show mid.current (slotOf dst) = _ from Storage.State.store_other st e (v := x-n) neq]
      exact dstSmall
    rw [Nat.add_comm n, Nat.mod_eq_of_lt fits] at q
    refine Ends.before ?_ q
    refine Ends.before ?_ (Storage.writeStep rfl ro (by simp)) (fun h => nomatch h)
    rw [store_touch]
    have d := done (e := e) (st := moved st e e.caller dst n) (n := n) hd
    rw [ro] at d
    exact d

def result (st : Storage.State) (e : Storage.Env) (dst n : Nat) : Result :=
  if e.caller ≠ 0 ∧ dst ≠ 0 ∧ dst ≠ e.self ∧ n ≤ st.current (slotOf e.caller) then
    if e.static then .fault else .commit (post st e dst n)
  else .reject

def afterAddress (e : Storage.Env) (dst : Nat) : Frame :=
  ⟨353,[e.self,dst,flag (dst = 0),dst],[]⟩

theorem body (hd : read 32 (i.data.drop 4) = dst) (hn : read 32 (i.data.drop 36) = n)
    (caller : e.caller < 2^160) (clean : dst < 2^160)
    (srcSmall : st.current (slotOf e.caller) ≤ 10^36)
    (dstSmall : st.current (slotOf dst) ≤ 10^36) :
    Ends i e (afterAddress e dst) st (result st e dst n) := by
  have path := valid i e st e.self dst (flag (dst = 0))
  have check : (flag (e.caller = 0) ||| (flag (e.self = dst) ||| flag (dst = 0))) = 0 ↔
      (e.caller ≠ 0 ∧ dst ≠ 0 ∧ dst ≠ e.self) := by
    rw [Nat.or_eq_zero_iff,Nat.or_eq_zero_iff,Proof.flag_zero,Proof.flag_zero,Proof.flag_zero]
    omega
  unfold result
  by_cases acceptable : e.caller ≠ 0 ∧ dst ≠ 0 ∧ dst ≠ e.self
  · rw [ite_eq_left (check.mpr acceptable)] at path
    refine Ends.before ?_ path
    have lead := amount i e st dst
    rw [hn] at lead
    simp only [ne_eq,acceptable.1,acceptable.2.1,acceptable.2.2,not_false_eq_true,true_and]
    by_cases zero : n = 0
    · rw [ite_eq_left zero] at lead
      rw [ite_eq_left (by omega)]
      refine Ends.before ?_ lead
      simpa only [post,ite_eq_left zero] using (done (e := e) (st := st) (n := n) hd)
    rw [ite_eq_right zero] at lead
    refine Ends.before ?_ lead
    have src := source i e st n dst
    rw [key _ caller] at src
    refine Ends.before ?_ src
    refine Ends.before ?_ (Storage.loadStep rfl (by simp))
    let k := slotOf e.caller
    let bal := st.current k
    have funds := funded i e (st.touch k) bal k n dst
    by_cases fits : n ≤ bal
    · rw [ite_eq_right (Nat.not_lt_of_ge fits)] at funds
      rw [ite_eq_left fits]
      refine Ends.before ?_ funds
      have select := target i e (st.touch k) bal k n dst
      by_cases self : e.caller = dst
      · rw [ite_eq_left self] at select
        refine Ends.before ?_ select
        simpa only [post,ite_eq_right zero,ite_eq_left self] using
          (doneSelf (e := e) (st := st.touch k) (n := n) hd k bal)
      rw [ite_eq_right self] at select
      refine Ends.before ?_ select
      have ns : n ≤ 10^36 := Nat.le_trans fits srcSmall
      simpa only [post,ite_eq_right zero,ite_eq_right self] using
        (moveBalances (e := e) (st := st) hd clean self fits (by unfold modulus; omega)
          (by unfold modulus; omega))
    rw [ite_eq_left (Nat.lt_of_not_ge fits)] at funds
    rw [ite_eq_right fits]
    exact (refuse _ (by simp)).before funds
  · rw [ite_eq_right (mt check.mp acceptable)] at path
    rw [ite_eq_right (fun h => acceptable ⟨h.1,h.2.1,h.2.2.1⟩)]
    exact (refuse _ (by simp)).before path

end FormalEVM.Liquidity.LP
