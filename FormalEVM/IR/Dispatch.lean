import FormalEVM.IR.Region

namespace FormalEVM.IR.Region
open EVM
set_option maxHeartbeats 800000
set_option maxRecDepth 8000

variable {c : Bytes} {pc value dest : Nat} {i : Input}

theorem push2 {xs : List Nat} {m : Bytes}
    (op : (c[pc]?.getD 0).toNat = 0x61) (arg : read 2 (c.drop (pc+1)) = value) :
    step c i ⟨pc,xs,m⟩ = .next 3 ⟨pc+3,value::xs,m⟩ := by
  simp only [step,op]
  rw [← arg]
  rfl

def sig (i : Input) := read 4 i.data

def header (c : Bytes) := sees c 0 [.op 0x5f,.op 0x35,.lit 1 224,.op 0x1c]

theorem extract (h : header c = true) : Path c i {} 11 ⟨5,[sig i],[]⟩ := by
  simp only [header,sees,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨a,b,⟨d,v⟩,f,_⟩ := h
  refine Path.first (g := 2) (b := ⟨1,[0],[]⟩) ?_ (by simp) ?_
  · simp only [step,a]
  refine Path.first (g := 3) (b := ⟨2,[read 32 i.data],[]⟩) ?_ (by simp) ?_
  · simp only [step,b]; rfl
  refine Path.first (g := 3) (b := ⟨4,[224,read 32 i.data],[]⟩)
    (Proof.Steps.push1 d v) (by simp) ?_
  refine Path.first (g := 3) (b := ⟨5,[sig i],[]⟩) ?_ (by simp) (.refl _)
  unfold sig
  rw [← selector]
  simp only [step,f]

def branch (c : Bytes) (pc tag dest : Nat) :=
  sees c pc [.op 0x80,.lit 4 tag,.op 0x14,.lit 2 dest,.op 0x57] &&
    decide (dest ∈ jumpdests c)

theorem test {x : Nat} (h : branch c pc value dest = true) :
    Path c i ⟨pc,[x],[]⟩ 22 ⟨if x = value then dest else pc+11,[x],[]⟩ := by
  simp only [branch,sees,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨a,⟨b,v⟩,d,⟨f,u⟩,j,_⟩,ok⟩ := h
  refine Path.first (g := 3) (b := ⟨pc+1,[x,x],[]⟩) ?_ (by simp) ?_
  · simp only [step,a]; rfl
  refine Path.first (Proof.Steps.push4 b v) (by simp) ?_
  refine Path.first (g := 3) (b := ⟨pc+7,[flag (value = x),x],[]⟩) ?_ (by simp) ?_
  · simp only [step,d]
  refine Path.first (push2 f u) (by simp) ?_
  refine Path.first (Proof.Steps.conditional j ok) (by simp) ?_
  by_cases eq : x = value
  · simp only [eq,flag,↓reduceIte,Nat.one_ne_zero]
    exact .refl _
  · simp only [eq,Ne.symm eq,flag,↓reduceIte]
    exact .refl _

variable {α : Type} (tag entry : α → Nat)

def dispatch (c : Bytes) (rejectPC : Nat) : Nat → List α → Bool
  | p, [] => decide (p = rejectPC)
  | p, m::ms => branch c p (tag m) (entry m) && dispatch c rejectPC (p+11) ms

def charge (x : Nat) : List α → Nat
  | [] => 0
  | m::ms => if x = tag m then 22 else 22 + charge x ms

def lookup (x : Nat) (ms : List α) := ms.find? fun m => decide (x = tag m)

theorem route (ms : List α) {x : Nat} (h : dispatch tag entry c dest pc ms = true) :
    Path c i ⟨pc,[x],[]⟩ (charge tag x ms)
      ⟨((lookup tag x ms).map entry).getD dest,[x],[]⟩ := by
  induction ms generalizing pc with
  | nil =>
    simp only [dispatch,decide_eq_true_eq] at h
    subst pc
    exact .refl _
  | cons m ms ih =>
    obtain ⟨one,more⟩ := Bool.and_eq_true_iff.mp h
    have path := test (i := i) (x := x) one
    by_cases eq : x = tag m
    · rw [ite_eq_left eq] at path
      simpa [charge,lookup,eq] using path
    · rw [ite_eq_right eq] at path
      simpa [charge,lookup,eq] using path.trans (ih more)

theorem start (ms : List α) (h : header c = true)
    (j : dispatch tag entry c dest 5 ms = true) :
    Path c i {} (11 + charge tag (sig i) ms)
      ⟨((lookup tag (sig i) ms).map entry).getD dest,[sig i],[]⟩ :=
  (extract h).trans (route tag entry ms j)

end FormalEVM.IR.Region
