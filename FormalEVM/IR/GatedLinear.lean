import FormalEVM.IR.GatedHead

/-! Linear selector dispatch after a five-byte transient gate. Both encodings
preserve the selector for the existing Fixed method entries. A miss falls
through to the following code. Entry checks and fallback handling are separate. -/
namespace FormalEVM.IR.GatedLinear
open EVM Region
set_option maxHeartbeats 700000

variable {c : Bytes} {p : Bucket.Plan} {i : Input}

/-- A padded selector can coincide with a zero-terminated tag. Its jump
    target is a checked CALLDATASIZE prologue before the ordinary ABI arm.
    All other tags land directly on the arm as before. -/
def landing (m : Bucket.Method) := if m.tag % 256 = 0 then m.pc - 8 else m.pc

def miss (p : Bucket.Plan) := 10 + 11 * p.methods.length

def check (c : Bytes) (p : Bucket.Plan) :=
  GatedBucket.header c && dispatch Bucket.Method.tag landing c (miss p) 10 p.methods

def cost (p : Bucket.Plan) (i : Input) := 11 + charge Bucket.Method.tag (sig i) p.methods

theorem extract (h : GatedBucket.header c = true) :
    Path c i ⟨5,[],[]⟩ 11 ⟨10,[sig i],[]⟩ := by
  simp only [GatedBucket.header,sees,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨a,b,⟨d,v⟩,f,_⟩ := h
  refine Path.first (g := 2) (b := ⟨6,[0],[]⟩) ?_ (by simp) ?_
  · simp only [step,a]
  refine Path.first (g := 3) (b := ⟨7,[read 32 i.data],[]⟩) ?_ (by simp) ?_
  · simp only [step,b]; rfl
  refine Path.first (g := 3) (b := ⟨9,[224,read 32 i.data],[]⟩)
    (Proof.Steps.push1 d v) (by simp) ?_
  refine Path.first (g := 3) (b := ⟨10,[sig i],[]⟩) ?_ (by simp) (.refl _)
  unfold sig
  rw [← selector]
  simp only [step,f]

theorem route (i : Input) (ok : check c p = true) :
    Path c i ⟨5,[],[]⟩ (cost p i)
      ⟨((Bucket.select p i).map landing).getD (miss p),[sig i],[]⟩ := by
  obtain ⟨head,arms⟩ := Bool.and_eq_true_iff.mp ok
  exact (extract head).trans (Region.route Bucket.Method.tag landing p.methods arms)

/-- PUSH1 saves one byte per entry when every target fits in a byte. -/
def miss1 (p : Bucket.Plan) := 10 + 10 * p.methods.length

def branch1 (c : Bytes) (pc : Nat) (m : Bucket.Method) :=
  sees c pc [.op 0x80,.lit 4 m.tag,.op 0x14,.lit 1 (landing m),.op 0x57] &&
    decide ((landing m) ∈ jumpdests c)

def dispatch1 (c : Bytes) (dest : Nat) : Nat → List Bucket.Method → Bool
  | pc, [] => decide (pc = dest)
  | pc, m::ms => branch1 c pc m && dispatch1 c dest (pc+10) ms

def check1 (c : Bytes) (p : Bucket.Plan) :=
  GatedBucket.header c && dispatch1 c (miss1 p) 10 p.methods

private theorem compare1 {pc x : Nat} {m : Bucket.Method} (ok : branch1 c pc m = true) :
    Path c i ⟨pc,[x],[]⟩ 22 ⟨if x = m.tag then (landing m) else pc+10,[x],[]⟩ := by
  simp only [branch1,sees,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨a,⟨b,v⟩,d,⟨f,u⟩,j,_⟩,dest⟩ := ok
  refine Path.first (g := 3) (b := ⟨pc+1,[x,x],[]⟩) ?_ (by simp) ?_
  · simp only [step,a]; rfl
  refine Path.first (Proof.Steps.push4 b v) (by simp) ?_
  refine Path.first (g := 3) (b := ⟨pc+7,[flag (m.tag = x),x],[]⟩) ?_ (by simp) ?_
  · simp only [step,d]
  refine Path.first (Proof.Steps.push1 f u) (by simp) ?_
  refine Path.first (Proof.Steps.conditional j dest) (by simp) ?_
  by_cases eq : x = m.tag
  · simp only [eq,flag,↓reduceIte,Nat.one_ne_zero]
    exact .refl _
  · simp only [eq,Ne.symm eq,flag,↓reduceIte]
    exact .refl _

private theorem arms1 {pc dest x : Nat} (ms : List Bucket.Method) (ok : dispatch1 c dest pc ms = true) :
    Path c i ⟨pc,[x],[]⟩ (charge Bucket.Method.tag x ms)
      ⟨((lookup Bucket.Method.tag x ms).map landing).getD dest,[x],[]⟩ := by
  induction ms generalizing pc with
  | nil =>
    simp only [dispatch1,decide_eq_true_eq] at ok
    subst pc
    exact .refl _
  | cons m ms ih =>
    obtain ⟨one,more⟩ := Bool.and_eq_true_iff.mp ok
    have path := compare1 (i := i) (x := x) one
    by_cases eq : x = m.tag
    · rw [ite_eq_left eq] at path
      simpa [charge,lookup,eq] using path
    · rw [ite_eq_right eq] at path
      simpa [charge,lookup,eq] using path.trans (ih more)

theorem route1 (i : Input) (ok : check1 c p = true) :
    Path c i ⟨5,[],[]⟩ (cost p i)
      ⟨((Bucket.select p i).map landing).getD (miss1 p),[sig i],[]⟩ := by
  obtain ⟨head,arms⟩ := Bool.and_eq_true_iff.mp ok
  exact (extract head).trans (arms1 p.methods arms)

end FormalEVM.IR.GatedLinear
