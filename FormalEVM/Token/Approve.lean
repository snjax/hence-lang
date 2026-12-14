import FormalEVM.Proof.Blocks
import FormalEVM.Token.AddressErrors
import FormalEVM.Token.Log
import FormalEVM.Token.Receipt
import FormalEVM.Token.Decode
import FormalEVM.DSL.Examples.TokenComplete

namespace FormalEVM.Token
open EVM
set_option maxRecDepth 12000
set_option maxHeartbeats 200000

def approvalTopic := eventTopic "Approval"

private theorem ownerGuard {i : Input} (ok : Decodes .approve i) (e : Storage.Env)
    (s : Storage.State) :
    Storage.Plain code i e {} s 122 ⟨if e.caller = 0 then 52 else 522,[arg i 4],[]⟩ s := by
  let dst := arg i 4
  refine Storage.join (k := 18) (Storage.Path.ofPure (decoded ok)) ?_
  refine Storage.first (g := 2) (b := ⟨518,[e.caller,dst],[]⟩) (t := s) rfl (by simp) ?_
  refine Storage.first (g := 3) (b := ⟨519,[flag (e.caller = 0),dst],[]⟩) (t := s) rfl (by simp) ?_
  refine Storage.first (g := 3) (b := ⟨521,[52,flag (e.caller = 0),dst],[]⟩) (t := s) rfl (by simp) ?_
  exact Storage.one (Storage.branchFlag (by rfl) (by rw [destinations]; decide)) (by simp)

private theorem bothGuards {i : Input} (ok : Decodes .approve i) (e : Storage.Env)
    (s : Storage.State) (owner : e.caller ≠ 0) :
    Storage.Plain code i e {} s 141 ⟨if arg i 4 = 0 then 61 else 527,[arg i 4],[]⟩ s := by
  let dst := arg i 4
  have p := ownerGuard ok e s
  rw [ite_eq_right owner] at p
  refine Storage.join (k := 19) p ?_
  refine Storage.first (g := 3) (b := ⟨523,[dst,dst],[]⟩) (t := s) rfl (by simp) ?_
  refine Storage.first (g := 3) (b := ⟨524,[flag (dst = 0),dst],[]⟩) (t := s) rfl (by simp) ?_
  refine Storage.first (g := 3) (b := ⟨526,[61,flag (dst = 0),dst],[]⟩) (t := s) rfl (by simp) ?_
  exact Storage.one (Storage.branchFlag (by rfl) (by rw [destinations]; decide)) (by simp)

private theorem rootPath (i : Input) (e : Storage.Env) (s : Storage.State) (dst : Nat) :
    Storage.Plain code i e ⟨527,[dst],[]⟩ s 69
      ⟨539,[allowanceRoot e.caller,dst],write 32 e.caller ++ write 32 1⟩ s := by
  let m := write 32 e.caller
  let m' := write 32 e.caller ++ write 32 1
  refine Storage.first (g := 2) (b := ⟨528,[e.caller,dst],[]⟩) (t := s) rfl (by simp) ?_
  refine Storage.first (g := 2) (b := ⟨529,[0,e.caller,dst],[]⟩) (t := s) rfl (by simp) ?_
  refine Storage.first (g := 6) (b := ⟨530,[dst],m⟩) (t := s) ?_ (by simp) ?_
  · exact Storage.mstore (n := 0) rfl rfl (by decide +kernel) (by simp [put,slice,m])
  refine Storage.first (g := 3) (b := ⟨532,[1,dst],m⟩) (t := s) rfl (by simp) ?_
  refine Storage.first (g := 3) (b := ⟨534,[32,1,dst],m⟩) (t := s) rfl (by simp) ?_
  refine Storage.first (g := 6) (b := ⟨535,[dst],m'⟩) (t := s) ?_ (by simp) ?_
  · apply Storage.step_next
    change Action.next (3+expand m 32 32) ⟨535,[dst],m'⟩ = _
    rw [expand,show m.length = 32 by rfl]
    rfl
  refine Storage.first (g := 3) (b := ⟨537,[64,dst],m'⟩) (t := s) rfl (by simp) ?_
  refine Storage.first (g := 2) (b := ⟨538,[0,64,dst],m'⟩) (t := s) rfl (by simp) ?_
  exact Storage.one (Storage.hashPair rfl) (by simp)

private theorem keyPath (i : Input) (e : Storage.Env) (s : Storage.State) (owner dst root : Nat) :
    Storage.Plain code i e ⟨539,[root,dst],write 32 owner ++ write 32 1⟩ s 61
      ⟨549,[mapSlot dst root,dst],write 32 dst ++ write 32 root⟩ s := by
  let m := write 32 owner ++ write 32 1
  let m' := write 32 owner ++ write 32 root
  let m'' := write 32 dst ++ write 32 root
  refine Storage.first (g := 3) (b := ⟨541,[32,root,dst],m⟩) (t := s) rfl (by simp) ?_
  refine Storage.first (g := 3) (b := ⟨542,[dst],m'⟩) (t := s) ?_ (by simp) ?_
  · apply Storage.step_next
    change Action.next (3+expand m 32 32) ⟨542,[dst],m'⟩ = _
    rw [expand,show m.length = 64 by rfl]
    rfl
  refine Storage.first (g := 3) (b := ⟨543,[dst,dst],m'⟩) (t := s) rfl (by simp) ?_
  refine Storage.first (g := 2) (b := ⟨544,[0,dst,dst],m'⟩) (t := s) rfl (by simp) ?_
  refine Storage.first (g := 3) (b := ⟨545,[dst],m''⟩) (t := s) ?_ (by simp) ?_
  · apply Storage.step_next
    change Action.next (3+expand m' 0 32) ⟨545,[dst],m''⟩ = _
    rw [expand,show m'.length = 64 by rfl]
    rfl
  refine Storage.first (g := 3) (b := ⟨547,[64,dst],m''⟩) (t := s) rfl (by simp) ?_
  refine Storage.first (g := 2) (b := ⟨548,[0,64,dst],m''⟩) (t := s) rfl (by simp) ?_
  exact Storage.one (Storage.hashPair rfl) (by simp)

private theorem amountPath (i : Input) (dst key root : Nat) :
    Path code i ⟨549,[key,dst],write 32 dst ++ write 32 root⟩ 17
      ⟨556,[key,arg i 36,dst],write 32 (arg i 36) ++ write 32 root⟩ := by
  let m := write 32 dst ++ write 32 root
  let n := arg i 36
  let m' := write 32 n ++ write 32 root
  refine Path.first (g := 3) (b := ⟨551,[36,key,dst],m⟩) rfl (by simp) ?_
  refine Path.first (g := 3) (b := ⟨552,[n,key,dst],m⟩) rfl (by simp) ?_
  refine Path.first (g := 3) (b := ⟨553,[n,n,key,dst],m⟩) rfl (by simp) ?_
  refine Path.first (g := 2) (b := ⟨554,[0,n,n,key,dst],m⟩) rfl (by simp) ?_
  refine Path.first (g := 3) (b := ⟨555,[n,key,dst],m'⟩) ?_ (by simp) ?_
  · change Action.next (3+expand m 0 32) ⟨555,[n,key,dst],m'⟩ = _
    rw [expand,show m.length = 64 by rfl]
    rfl
  refine Path.first (g := 3) (b := ⟨556,[key,n,dst],m'⟩) rfl (by simp) (.refl _)

theorem approveBeforeStore {i : Input} (ok : Decodes .approve i) (e : Storage.Env)
    (s : Storage.State) (owner : e.caller ≠ 0) (spender : arg i 4 ≠ 0) :
    Storage.Plain code i e {} s 288
      ⟨556,[allowanceSlot e.caller (arg i 4),arg i 36,arg i 4],
        write 32 (arg i 36) ++ write 32 (allowanceRoot e.caller)⟩ s := by
  have guards := bothGuards ok e s owner
  rw [ite_eq_right spender] at guards
  let dst := arg i 4
  let root := allowanceRoot e.caller
  unfold allowanceSlot
  exact Storage.join (Storage.join (Storage.join guards (rootPath i e s dst))
    (keyPath i e s e.caller dst root)) (Storage.Path.ofPure (amountPath i dst (mapSlot dst root) root))

private theorem approvalLog (i : Input) (e : Storage.Env) (s : Storage.State) (dst n root : Nat)
    (ok : e.static = false) :
    Storage.Plain code i e ⟨557,[dst],write 32 n ++ write 32 root⟩ s 1780
      (logEnd (write 32 root)) (logged s e approvalTopic e.caller dst n) := by
  let m := write 32 n ++ write 32 root
  refine Storage.join (g := 5) ?_ (logPath i e s approvalTopic e.caller dst n _ ok)
  refine Storage.first (g := 2) (b := ⟨558,[e.caller,dst],m⟩) (t := s) rfl (by simp) ?_
  rw [show approvalTopic = read 32 (code.drop 559) by decide +kernel]
  exact Storage.one rfl (by simp)

def approveCost (e : Storage.Env) (s : Storage.State) (dst n : Nat) :=
  Storage.writePrice s e (allowanceSlot e.caller dst) n

def approveAfter (e : Storage.Env) (s : Storage.State) (dst n : Nat) :=
  logged (s.store e (allowanceSlot e.caller dst) n) e approvalTopic e.caller dst n

private theorem writePath (i : Input) (e : Storage.Env) (s : Storage.State) (dst n root : Nat)
    (ok : e.static = false) :
    let fee := approveCost e s dst n
    Storage.Path code i e ⟨556,[allowanceSlot e.caller dst,n,dst],write 32 n ++ write 32 root⟩ s
      (fee+1780) (max 2301 (fee+1780)) (logEnd (write 32 root)) (approveAfter e s dst n) := by
  let key := allowanceSlot e.caller dst
  let m := write 32 n ++ write 32 root
  have store := Storage.writeStep (code := code) (i := i) (s := s)
    (pc := 556) (key := key) (value := n) (stk := [dst]) (mem := m) rfl ok (by simp)
  have path := store.trans (approvalLog i e (s.store e key n) dst n root ok)
  rw [Nat.max_assoc,Nat.max_eq_right (Nat.le_add_right _ _)] at path
  exact path

private theorem staticFail {i : Input} (ok : Decodes .approve i) (e : Storage.Env)
    (s : Storage.State) (owner : e.caller ≠ 0) (spender : arg i 4 ≠ 0) (stop : e.static = true)
    (gas : Nat) : Storage.run code i e gas s = (.exception,s) := by
  exact Storage.fail (approveBeforeStore ok e s owner spender) (Storage.staticWrite rfl stop) gas

private theorem finishWrite {i : Input} {e : Storage.Env} {s post : Storage.State}
    {a b : Frame} {fee : Nat}
    (p : Storage.Plain code i e {} s 288 a s)
    (q : Storage.Path code i e a s (fee+1780) (max 2301 (fee+1780)) b post)
    (halt : Storage.step code i e b post = .halt 0 false (write 32 1))
    (gas : Nat) :
    Storage.run code i e gas s =
      if gas < 288 + max 2301 (fee+1780) then (.exception,s)
      else (.done false (write 32 1) (gas-(2068+fee)),post) := by
  have h := Storage.finish (p.trans q) halt gas
  have bound : 288 + (fee+1780) ≤ 288 + max 2301 (fee+1780) := by omega
  simp only [Nat.add_zero,Nat.max_eq_right (Nat.le_add_right _ _),Nat.max_eq_left bound] at h
  rw [show 288+(fee+1780) = 2068+fee by omega] at h
  exact h

private theorem approveWrite {i : Input} (ok : Decodes .approve i) (e : Storage.Env)
    (s : Storage.State) (owner : e.caller ≠ 0) (spender : arg i 4 ≠ 0) (writeOK : e.static = false)
    (gas : Nat) :
    let fee := approveCost e s (arg i 4) (arg i 36)
    Storage.run code i e gas s =
      if gas < 288 + max 2301 (fee+1780) then (.exception,s)
      else (.done false (write 32 1) (gas-(2068+fee)),approveAfter e s (arg i 4) (arg i 36)) := by
  have p := approveBeforeStore ok e s owner spender
  have q := writePath i e s (arg i 4) (arg i 36) (allowanceRoot e.caller) writeOK
  exact finishWrite p q (logHalt i e _ _) gas

open DSL.Examples.Token (approvePlan approveNext)

/-- Includes all intermediate gas budgets, both zero-address typed errors,
    the static write prohibition and the exact indexed Approval event. -/
theorem approveReceipt {i : Input} {keys : Scope} {s : DSL.State} {st : Storage.State}
    {e : Storage.Env} (ok : Decodes .approve i) (rep : Represents keys st s)
    (sep : Apart keys (.allowance e.caller (arg i 4))) :
    Receipt keys .bool i e st s (approvePlan e.caller (arg i 4) (arg i 36) e.static).toOutcome
      (approveNext s e.caller (arg i 4) (arg i 36) e.static) := by
  by_cases owner : e.caller = 0
  · have p := ownerGuard ok e st
    rw [ite_eq_left owner] at p
    obtain ⟨_,q,halt⟩ := invalidApproverPath i e st [arg i 4] [] (by simp) (by simp)
    simp only [approvePlan,approveNext,owner,ne_eq,not_true_eq_false,false_and,ite_false,ite_true]
    exact Receipt.ofRevert (Storage.join p q) halt
      (.address (name := "ERC20InvalidApprover") (a := 0) (by decide +kernel))
  by_cases spender : arg i 4 = 0
  · have p := bothGuards ok e st owner
    rw [ite_eq_left spender] at p
    obtain ⟨_,q,halt⟩ := invalidSpenderPath i e st [arg i 4] [] (by simp) (by simp)
    simp only [approvePlan,approveNext,owner,spender,ne_eq,not_true_eq_false,and_false,
      false_and,ite_false,ite_true]
    exact Receipt.ofRevert (Storage.join p q) halt
      (.address (name := "ERC20InvalidSpender") (a := 0) (by decide +kernel))
  cases stop : e.static with
  | true =>
    simp only [approvePlan,approveNext,owner,spender,Bool.true_eq_false,and_false,ite_false,ite_true]
    exact .readonly stop (staticFail ok e st owner spender stop)
  | false =>
    simp only [approvePlan,approveNext,owner,spender,ne_eq,not_false_eq_true,true_and,
      Bool.false_eq_true,ite_false,ite_true]
    let fee := approveCost e st (arg i 4) (arg i 36)
    refine .commit (cost := 2068+fee) (need := 288 + max 2301 (fee+1780))
      (post := approveAfter e st (arg i 4) (arg i 36)) .yes ?_ ?_ (by omega)
      (approveWrite ok e st owner spender stop)
    · exact .event (name := "Approval") (a := e.caller) (b := arg i 4) (n := arg i 36)
        (by decide +kernel)
    · intro a member
      exact (rep a member).approve e _ (sep a member)

end FormalEVM.Token
