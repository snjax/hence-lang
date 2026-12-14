import FormalEVM.Proof.Inventory.Complement.Check

namespace FormalEVM.Proof.Inventory.Complement
open EVM IR.Region
set_option maxHeartbeats 700000
set_option maxRecDepth 8000

variable {c : Bytes} {i : Input} {pc dest total x paid n v : Nat} {other : Bool}
  {s : Storage.State} {e : Storage.Env}

def writeBudget (s : Storage.State) (e : Storage.Env) (paid total : Nat) (other : Bool)
    (n : Nat) : Budget :=
  let base := questionFee s paid total other + 5
  let fee := price (s.touch 0) e 0 (changed other (s.current 0) n)
  ⟨base + fee,base + max 2301 fee⟩

theorem affordable : (writeBudget s e paid total other n).spent ≤
    (writeBudget s e paid total other n).need := Nat.add_le_add_left (Nat.le_max_right _ _) _

def response (s : Storage.State) (e : Storage.Env) (paid total : Nat) (other : Bool)
    (n gas : Nat) : Storage.Outcome :=
  let b := writeBudget s e paid total other n
  if n ≤ project total other (s.current 0) then
    if e.static then (.exception,s)
    else if gas < b.need then (.exception,s)
    else (.done false [] (gas-b.spent),updated other s e n)
  else denied s (questionFee s paid total other + 5) gas

private theorem arithmetic (op : (c[pc]?.getD 0).toNat = if other then 1 else 3)
    (le : v ≤ total) (fits : total < modulus) (ok : n ≤ project total other v) :
    step c i ⟨pc,[v,n,x],[]⟩ = .next 3 ⟨pc+1,[changed other v n,x],[]⟩ := by
  cases other
  · change (c[pc]?.getD 0).toNat = 3 at op
    change n ≤ v at ok
    simp only [step,op,difference ok (Nat.lt_of_le_of_lt le fits)]
    rfl
  · change (c[pc]?.getD 0).toNat = 1 at op
    change n ≤ total - v at ok
    simp only [step,op,Nat.mod_eq_of_lt (show v+n < modulus by omega)]
    rfl

private theorem singleWrite {a b : Frame} {t u : Storage.State} {fee : Nat}
    (pre : Storage.Plain c i e {} s paid a t)
    (write : Storage.Path c i e a t fee (max 2301 fee) b u)
    (stop : step c i b = .halt 0 false []) (gas : Nat) :
    Storage.run c i e gas s =
      if gas < paid + max 2301 fee then (.exception,s)
      else (.done false [] (gas-(paid+fee)),u) := by
  have path := pre.trans write
  have fin := Storage.finish path (Storage.step_halt stop) gas
  rw [show max (max paid (paid + max 2301 fee)) (paid+fee+0) = paid + max 2301 fee by omega] at fin
  exact fin

theorem execute (ok : moveCode c pc dest total other = true) (bad : reject c dest = true)
    (le : s.current 0 ≤ total) (fits : total < modulus)
    (p : Path c i {} paid ⟨pc,[x],[]⟩) (gas : Nat) :
    Storage.run c i e gas s = response s e paid total other (amount i) gas := by
  have probe := inquire (e := e) ok bad le fits p
  dsimp only [response]
  by_cases funded : amount i ≤ project total other (s.current 0)
  · rw [ite_eq_left funded] at probe ⊢
    let q := projectEnd (pc+7) total other+4
    have arm : sees c q [.op (if other then 1 else 3),.op 0x5f,.op 0x55,.op 0] = true :=
      (Bool.and_eq_true_iff.mp ok).2
    simp only [sees,Bool.and_eq_true,decide_eq_true_eq] at arm
    obtain ⟨a,b,w,z,_⟩ := arm
    have pre : Path c i ⟨q,[s.current 0,amount i,x],[]⟩ 5
        ⟨q+2,[0,changed other (s.current 0) (amount i),x],[]⟩ := by
      refine Path.first (arithmetic a le fits funded) (by simp) ?_
      refine Path.first (g := 2) ?_ (by simp) (.refl _)
      simp only [step,b]
    have before := Storage.join probe (Storage.Path.ofPure pre)
    cases mode : e.static
    · have stop : step c i ⟨q+3,[x],[]⟩ = .halt 0 false [] := by simp only [step,z]
      exact singleWrite before (store w mode (by simp)) stop gas
    · exact Storage.fail before (violation w mode) gas
  · rw [ite_eq_right funded] at probe ⊢
    exact abort bad (by simp) probe gas

end FormalEVM.Proof.Inventory.Complement
