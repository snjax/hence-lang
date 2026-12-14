import FormalEVM.IR.Ledger.Split
import FormalEVM.IR.Ledger.Gate
import FormalEVM.IR.Ledger.Kernel
import FormalEVM.DSL.Ledger.Effect

namespace FormalEVM.IR.Ledger
open EVM Region DSL.Ledger
open Token (arg)
set_option maxRecDepth 8000
set_option maxHeartbeats 1500000

def action : Op → Token.Method
  | .total => .totalSupply
  | .balance => .balanceOf
  | .allowance => .allowance
  | .send | .split _ => .transfer
  | .spend => .transferFrom
  | .approve => .approve
  | .word _ | .formula _ _ => .name

def tag : Op → Token.Method
  | .split _ => Operands.tag true
  | .formula pair _ => Operands.tag pair
  | op => action op

def landing : Op → Nat
  | .total => totalSupplyPC
  | .balance => balanceOfPC
  | .allowance => allowancePC
  | .send => transferPC
  | .spend => transferFromPC
  | .approve => approvePC
  | .word _ | .formula _ _ | .split _ => 13

def bind (c : Bytes) (pc g : Nat) (op : Op) : Bool :=
  match op with
  | .split f => Operands.check c pc true && Split.check c (pc+14) f
  | .formula pair f =>
    let body := pc + Operands.size pair
    Operands.check c pc pair && Eval.check g c body f &&
      edge c (Eval.after g body f) 13 && decide (Eval.peak f ≤ 1024 ∧ Eval.fee f ≤ 75000)
  | .word n => constant c pc 13 n
  | op => direct c pc (landing op)

def finish (client : Bytes) (pc : Nat) : Op → Nat
  | .split _ => pc+14
  | .formula pair _ => pc + Operands.size pair
  | .total => (fragment client).supply
  | .balance => (fragment client).owner
  | .allowance => (fragment client).pair
  | .send => (fragment client).receiver
  | .spend => (fragment client).fromPair
  | .approve => (fragment client).spender
  | .word _ => (fragment client).reply

def stack (i : Input) : Op → List Nat
  | .total | .formula _ _ | .split _ => []
  | .balance | .allowance | .approve => [arg i 4]
  | .send => [arg i 4,0]
  | .spend => [arg i 4,arg i 36,1]
  | .word n => [n]

def fee : Op → Nat
  | .split _ => Operands.cost true
  | .formula pair _ => Operands.cost pair
  | .total => 14
  | .balance | .approve => 14+28
  | .allowance => 14+37
  | .send => 14+30
  | .spend => 14+43
  | .word n => 2 + Proof.Inventory.Boot.pushFee n + 11

theorem maxFee (op : Op) : fee op ≤ 57 := by
  cases op <;> simp [fee,Proof.Inventory.Boot.pushFee,Operands.cost] <;> split <;> decide

theorem clean (op : Op) (i : Input) :
    Token.dirty (tag op) i = 0 ↔ op.Clean (arg i 4) (arg i 36) := by
  have h : ∀ n : Nat, n >>> 160 = 0 ↔ n < 2^160 := fun n => by
    rw [Nat.shiftRight_eq_div_pow,Nat.div_eq_zero_iff_lt (by decide)]
  cases op with
  | formula pair f => cases pair <;> simp [tag,Operands.tag,Op.Clean,Token.dirty,Nat.shiftRight_or_distrib,Nat.or_eq_zero_iff,h,and_comm]
  | _ => simp [tag,action,Operands.tag,Op.Clean,Token.dirty,Nat.shiftRight_or_distrib,Nat.or_eq_zero_iff,h,and_comm]

variable {client : Bytes} {pc g : Nat}

theorem prepare (i : Input) (e : Storage.Env) (s : Storage.State) (op : Op)
    (h : bind (image client) pc g op = true) :
    Storage.Plain (image client) i e ⟨pc,[sig i],[]⟩ s (fee op)
      ⟨if Token.dirty (tag op) i = 0 then finish client pc op else 9,stack i op,[]⟩ s := by
  cases op with
  | formula pair f =>
    simp only [bind,Bool.and_eq_true] at h
    exact Storage.Path.ofPure (Operands.prepare h.1.1.1
      (of_decide_eq_true (Bool.and_eq_true_iff.mp (fragment client).rejectValid).2))
  | split f =>
    simp only [bind,Bool.and_eq_true] at h
    exact Storage.Path.ofPure (Operands.prepare h.1
      (of_decide_eq_true (Bool.and_eq_true_iff.mp (fragment client).rejectValid).2))
  | word n => exact Storage.Path.ofPure (constantPath h)
  | total => exact Storage.Path.ofPure (directPath h)
  | balance => exact Storage.join (Storage.Path.ofPure (directPath h)) (Paths.checkBalance client i e s)
  | approve => exact Storage.join (Storage.Path.ofPure (directPath h)) (Paths.checkSpender client i e s)
  | send => exact Storage.join (Storage.Path.ofPure (directPath h)) (Paths.checkReceiver client i e s)
  | spend => exact Storage.join (Storage.Path.ofPure (directPath h)) (Paths.checkFrom client i e s)
  | allowance =>
    simp only [tag,action,Token.dirty,Nat.or_comm (arg i 36)]
    exact Storage.join (Storage.Path.ofPure (directPath h)) (Paths.checkPair client i e s)

theorem headerPath (client : Bytes) (i : Input) (e : Storage.Env) (s : Storage.State) :
    Storage.Plain (image client) i e {} s 23 ⟨tablePC,[sig i],[]⟩ s := by
  have p := Paths.head client i e s
  rw [List.drop_zero,selector] at p
  have step := enter (c := image client) (pc := 313) (i := i) (xs := [sig i]) rfl (by simp)
  exact Storage.join p (Storage.Path.ofPure step)

theorem rejected (client : Bytes) : Region.reject (image client) 9 = true :=
  (fragment client).rejectValid
end FormalEVM.IR.Ledger
