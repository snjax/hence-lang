import FormalEVM.IR.Ledger.Adapter
import FormalEVM.IR.Bounded
import FormalEVM.DSL.Ledger.Term
import FormalEVM.LP.Layout
import FormalEVM.Token.Address

/- An expression certificate checks every original byte at its own PC.
   Compilation uses a right-to-left postorder, so SUB and DIV consume
   the mathematical left operand first. Issuance is constant-folded. -/
namespace FormalEVM.IR.Ledger.Eval
open DSL.Ledger EVM Region Proof.Inventory.Boot
open Token (arg)
set_option maxHeartbeats 900000
set_option maxRecDepth 8000

def opcode : Calc → Nat
  | .add => 1 | .sub => 3 | .mul => 2 | .div => 4

def fee : Term → Nat
  | .lit _ | .shares => 3
  | .units _ => 2112
  | .combine _ a b => fee b + fee a + 5

def peak : Term → Nat
  | .lit _ | .shares => 1
  | .units _ => 2
  | .combine _ a b => max (peak b) (peak a + 1)

def after (g pc : Nat) : Term → Nat
  | .lit n => advance pc n
  | .shares => advance pc g
  | .units _ => pc+7
  | .combine _ a b => after g (after g pc b) a + 1

def offset (second : Bool) := if second then 36 else 4

def check (g : Nat) (c : Bytes) (pc : Nat) : Term → Bool
  | .lit n => literal c pc n
  | .shares => literal c pc g
  | .units second =>
    sees c pc [.lit 1 (offset second),.op 0x35,.lit 1 2,.op 1,.op 0x54]
  | .combine op a b =>
    check g c pc b && check g c (after g pc b) a &&
    sees c (after g (after g pc b) a) [.op (opcode op)]

def reads (i : Input) (st : Storage.State) : Term → Storage.State
  | .units second => st.touch (LP.units (arg i (offset second)))
  | .combine _ a b => reads i (reads i st b) a
  | _ => st

variable {c : Bytes} {i : Input} {e : Storage.Env} {s : DSL.State}
  {live : LP.Scope} {st u : Storage.State} {g pc n cap : Nat} {tail : List Nat} {pair : Bool}

theorem unchanged (i : Input) (u : Storage.State) (t : Term) :
    (reads i u t).current = u.current ∧ (reads i u t).logs = u.logs := by
  induction t generalizing u with
  | combine op a b ih jh =>
    simp only [reads,(ih _).1,(ih _).2,(jh _).1,(jh _).2,and_self]
  | _ => exact ⟨rfl,rfl⟩

theorem combine {a b : Nat} {op : Calc} (seen : sees c pc [.op (opcode op)] = true)
    (lim : tail.length+1 ≤ 1024) (word : op.apply a b < modulus)
    (funded : op = .sub → b ≤ a) :
    ∃ gas, gas ≤ 5 ∧ Path c i ⟨pc,a::b::tail,[]⟩ gas ⟨pc+1,op.apply a b::tail,[]⟩ := by
  simp only [sees,Bool.and_eq_true,decide_eq_true_eq] at seen
  cases op <;> simp [opcode,Calc.apply] at *
  · exact ⟨3,by decide,.cons (g := 3) (by simp only [step,seen,Nat.mod_eq_of_lt word]) (by simpa) (.refl _)⟩
  · have h : (a+modulus-b)%modulus = a-b := by
      rw [Nat.add_comm,Nat.add_sub_assoc funded,Nat.add_mod_left,Nat.mod_eq_of_lt word]
    exact ⟨3,by decide,.cons (g := 3) (by simp only [step,seen,h]) (by simpa) (.refl _)⟩
  · exact ⟨5,by decide,.cons (g := 5) (by simp only [step,seen,Nat.mod_eq_of_lt word]) (by simpa) (.refl _)⟩
  · exact ⟨5,by decide,.cons (g := 5) (by simp only [step,seen]) (by simpa) (.refl _)⟩

private theorem load (rep : LP.Represents live u s) {second : Bool}
    (seen : check g c pc (.units second) = true)
    (clean : arg i (offset second) < 2^160) (lim : tail.length+2 ≤ 1024)
    (atPC : Reached c i e st cap ⟨pc,tail,[]⟩ u) :
    Reached c i e st (cap+2112)
      ⟨pc+7, DSL.LP.balance s (arg i (offset second))::tail,[]⟩
      (u.touch (LP.units (arg i (offset second)))) := by
  simp only [check,sees,Bool.and_eq_true,decide_eq_true_eq] at seen
  obtain ⟨⟨a,v⟩,b,⟨d,w⟩,f,k,_⟩ := seen
  let address := arg i (offset second)
  have path : Path c i ⟨pc,tail,[]⟩ 12 ⟨pc+6,LP.units address::tail,[]⟩ := by
    refine Path.first (Proof.Steps.push1 a v) (by simp;omega) ?_
    refine Path.first (g := 3) (b := ⟨pc+3,address::tail,[]⟩) ?_ (by simp;omega) ?_
    · simp only [step,b]
      rfl
    refine Path.first (Proof.Steps.push1 d w) (by simp;omega) ?_
    refine Path.first (g := 3) ?_ (by simp;omega) (.refl _)
    simp only [step,f]
    rw [LP.unitKey (a := address) clean]
  have result := (atPC.fixed (Storage.Path.ofPure path)).load k (by omega)
  rw [rep.funds _ clean] at result
  exact result

private theorem number (ok : literal c pc n = true)
    (room : tail.length+1 ≤ 1024)
    (entry : Reached c i e st cap ⟨pc,tail,[]⟩ u) :
    Reached c i e st (cap+3) ⟨advance pc n,n::tail,[]⟩ u :=
  (entry.fixed (Storage.Path.ofPure (push ok (by omega)))).relax
    (by unfold pushFee; split <;> omega)

theorem path (v : DSL.LP.Valid s) (eq : DSL.LP.supply s = g)
    (clean : arg i 4 < 2^160 ∧ (pair = true → arg i 36 < 2^160))
    {f : Term} (safe : f.safe g pair = true)
    (valid : check g c pc f = true) (room : tail.length + peak f ≤ 1024)
    (rep : LP.Represents live u s) (entry : Reached c i e st cap ⟨pc,tail,[]⟩ u) :
    Reached c i e st (cap + fee f)
      ⟨after g pc f,f.value s (arg i 4) (arg i 36)::tail,[]⟩ (reads i u f) := by
  induction f generalizing pc tail u cap with
  | lit n => exact number valid room entry
  | shares =>
    rw [Term.value,eq]
    exact number valid room entry
  | units second =>
    cases second with
    | false => exact load (second := false) (g := g) rep valid clean.1 room entry
    | true =>
      have yes : pair = true := safe
      exact load (second := true) (g := g) rep valid (clean.2 yes) room entry
  | combine op a b ih jh =>
    have fits := (Term.bounded v eq (arg i 4) (arg i 36) safe).2
    simp only [check,Bool.and_eq_true] at valid
    simp only [Term.safe,Bool.and_eq_true] at safe
    obtain ⟨⟨bOk,aOk⟩,opOk⟩ := valid
    obtain ⟨⟨⟨aSafe,bSafe⟩,dom⟩,_⟩ := safe
    have less : op = .sub → b.value s (arg i 4) (arg i 36) ≤
        a.value s (arg i 4) (arg i 36) := by
      rintro rfl
      have ua := (Term.bounded v eq (arg i 4) (arg i 36) aSafe).1
      have ub := (Term.bounded v eq (arg i 4) (arg i 36) bSafe).1
      simp only [Calc.domain,decide_eq_true_eq] at dom
      exact Nat.le_trans ub.2 (Nat.le_trans dom ua.1)
    simp only [peak] at room
    have first := jh bSafe bOk (by omega) rep entry
    have second := ih aSafe aOk (by simp;omega) (rep.same (unchanged i u b).1) first
    obtain ⟨gas,small,last⟩ := combine (i := i) (tail := tail) opOk (by omega) fits less
    apply (second.fixed (Storage.Path.ofPure last)).relax
    simp only [fee]
    omega

end FormalEVM.IR.Ledger.Eval
