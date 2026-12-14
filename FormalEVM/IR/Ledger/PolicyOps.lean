import FormalEVM.DSL.Ledger.Effect
import FormalEVM.IR.Ledger.Adapter
import FormalEVM.Token.Address

/- Internally callable precondition blocks. Both outcomes leave all registers
   below the comparison untouched. No storage access or logging is permitted. -/
namespace FormalEVM.IR.Ledger.Policy
open EVM Region DSL.Ledger Proof.Inventory.Boot
open Token (arg)
set_option maxRecDepth 8000
set_option maxHeartbeats 700000

def args (i : Input) (op : Op) := op.arguments (arg i 4) (arg i 36) (arg i 68)

private theorem position (op : Op) (i : Input) (k : Nat) (h : k < op.prototype.inputs.length) :
    (args i op)[k]? = some (arg i (4+32*k)) := by
  cases op with
  | formula p f =>
    cases p <;> simp [Op.prototype,DSL.LP.read,inputs] at h
    all_goals cases k with
      | zero => rfl
      | succ n =>
        cases n with
        | zero => first | omega | rfl
        | succ => omega
  | _ =>
    simp only [Op.prototype,DSL.LP.transferMethod,DSL.LP.transferFromMethod,DSL.LP.approveMethod,
      DSL.LP.read,Portion.method,List.length_cons,List.length_nil] at h
    all_goals
      have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
      rcases this with rfl|rfl|rfl <;> first | omega | rfl

def after (pc : Nat) : Operand → Nat
  | .arg _ => pc+3
  | .sender => pc+1
  | .addr n | .lit n => advance pc n

def cost : Operand → Nat
  | .arg _ => 6
  | .sender => 2
  | .addr n | .lit n => pushFee n

def load (c : Bytes) (pc : Nat) : Operand → Bool
  | .arg k => sees c pc [.lit 1 (4+32*k),.op 0x35]
  | .sender => sees c pc [.op 0x33]
  | .addr n | .lit n => literal c pc n

variable {c : Bytes} {i : Input} {e : Storage.Env} {s : Storage.State} {pc : Nat}

private theorem self {xs : List Nat} (h : (c[pc]?.getD 0).toNat = 0x33)
    (lim : xs.length < 1024) :
    Storage.Plain c i e ⟨pc,xs,[]⟩ s 2 ⟨pc+1, e.caller :: xs,[]⟩ s := by
  refine Storage.one ?_ (by simp;omega)
  unfold Storage.step EVM.step
  dsimp only
  rw [h]
  rfl

private theorem readArg {x : Nat} {xs : List Nat} (h : (c[pc]?.getD 0).toNat = 0x35) :
    step c i ⟨pc,x::xs,[]⟩ = .next 3 ⟨pc+1,arg i x::xs,[]⟩ := by
  unfold EVM.step
  dsimp only
  rw [h]
  rfl

private theorem loadData {x : Nat} {xs : List Nat}
    (h : sees c pc [.lit 1 x,.op 0x35] = true) (lim : xs.length < 1024) :
    Path c i ⟨pc,xs,[]⟩ 6 ⟨pc+3,arg i x::xs,[]⟩ := by
  simp only [sees,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨a,n⟩,b,_⟩ := h
  refine Path.first (Proof.Steps.push1 a n) (by simp;omega) ?_
  refine Path.first (readArg b) (by simp;omega) ?_
  exact .refl _

private theorem via (xs : List Nat) (lim : xs.length < 1024)
    (word : Nat → Nat)
    (read : ∀ k, load c pc (.arg k) = true →
      Path c i ⟨pc,xs,[]⟩ 6 ⟨pc+3,word k::xs,[]⟩)
    (vs : List Nat) (length : Nat) (pos : ∀ k, k < length → vs[k]? = some (word k))
    (a : Operand) (ok : a.fits length = true) (h : load c pc a = true) :
    Storage.Plain c i e ⟨pc,xs,[]⟩ s (cost a)
      ⟨after pc a, a.value e.caller vs :: xs,[]⟩ s := by
  cases a with
  | lit n | addr n =>
    exact Storage.Path.ofPure (push (i := i) (c := c) (pc := pc) (n := n) h lim)
  | sender =>
    simp only [load,sees,Bool.and_eq_true,decide_eq_true_eq] at h
    exact self (i := i) (e := e) (s := s) h.1 lim
  | arg k =>
    simp only [Operand.value, pos k (of_decide_eq_true ok), Option.getD_some]
    exact Storage.Path.ofPure (read k h)

theorem fetch (op : Op) (a : Operand) {xs : List Nat}
    (ok : a.fits op.prototype.inputs.length = true) (h : load c pc a = true)
    (lim : xs.length < 1024) :
    Storage.Plain c i e ⟨pc,xs,[]⟩ s (cost a)
      ⟨after pc a, a.value e.caller (args i op) :: xs,[]⟩ s := by
  refine via xs lim (fun k => arg i (4+32*k)) ?_ _ _ (position op i) a ok h
  intro k hk
  exact loadData (x := 4+32*k) (i := i) (c := c) (pc := pc) hk lim

def comparison (c : Bytes) (pc : Nat) : Comparison → Bool
  | .eq => sees c pc [.op 0x14,.op 0x15,.lit 1 9,.op 0x57]
  | .ne => sees c pc [.op 0x14,.lit 1 9,.op 0x57]
  | .lt => sees c pc [.op 0x10,.op 0x15,.lit 1 9,.op 0x57]
  | .le => sees c pc [.op 0x11,.lit 1 9,.op 0x57]

def width : Comparison → Nat
  | .eq | .lt => 5
  | .ne | .le => 4

def price : Comparison → Nat
  | .eq | .lt => 19
  | .ne | .le => 16

theorem compare (t : Comparison) (x y q : Nat) (h : comparison c pc t = true)
    (valid : 9 ∈ jumpdests c) :
    Path c i ⟨pc,[x,y,q],[]⟩ (price t)
      ⟨if t.test x y then pc+width t else 9,[q],[]⟩ := by
  cases t <;> simp only [comparison,sees,Bool.and_eq_true,decide_eq_true_eq] at h
  all_goals simp only [price]
  case eq =>
    obtain ⟨a,b,⟨u,v⟩,j,_⟩ := h
    refine Path.first (g := 3) (b := ⟨pc+1,[flag (x = y),q],[]⟩) ?_ (by simp) ?_
    · simp only [step,a]
    refine Path.first (g := 3) (b := ⟨pc+2,[flag (flag (x = y) = 0),q],[]⟩) ?_ (by simp) ?_
    · simp only [step,b]
    refine Path.first (Proof.Steps.push1 u v) (by simp) ?_
    refine Path.first (Proof.Steps.conditional j valid) (by simp) ?_
    by_cases eq : x = y <;> simp [flag,eq,Comparison.test,width] <;> exact .refl _
  case ne =>
    obtain ⟨a,⟨u,v⟩,j,_⟩ := h
    refine Path.first (g := 3) (b := ⟨pc+1,[flag (x = y),q],[]⟩) ?_ (by simp) ?_
    · simp only [step,a]
    refine Path.first (Proof.Steps.push1 u v) (by simp) ?_
    refine Path.first (Proof.Steps.conditional j valid) (by simp) ?_
    by_cases eq : x = y <;> simp [flag,eq,Comparison.test,width] <;> exact .refl _
  case lt =>
    obtain ⟨a,b,⟨u,v⟩,j,_⟩ := h
    refine Path.first (g := 3) (b := ⟨pc+1,[flag (x < y),q],[]⟩) ?_ (by simp) ?_
    · simp only [step,a]
    refine Path.first (g := 3) (b := ⟨pc+2,[flag (flag (x < y) = 0),q],[]⟩) ?_ (by simp) ?_
    · simp only [step,b]
    refine Path.first (Proof.Steps.push1 u v) (by simp) ?_
    refine Path.first (Proof.Steps.conditional j valid) (by simp) ?_
    by_cases eq : x < y <;> simp [flag,eq,Comparison.test,width] <;> exact .refl _
  case le =>
    obtain ⟨a,⟨u,v⟩,j,_⟩ := h
    refine Path.first (g := 3) (b := ⟨pc+1,[flag (y < x),q],[]⟩) ?_ (by simp) ?_
    · simp only [step,a]
    refine Path.first (Proof.Steps.push1 u v) (by simp) ?_
    refine Path.first (Proof.Steps.conditional j valid) (by simp) ?_
    by_cases eq : y < x <;> simp [flag,eq,Comparison.test,width,← Nat.not_lt] <;> exact .refl _

end FormalEVM.IR.Ledger.Policy
