import FormalEVM.IR.BucketResult
import FormalEVM.IR.Guard
import FormalEVM.IR.Bounded

namespace FormalEVM.IR.Bucket
open EVM Region
set_option maxHeartbeats 1200000

variable {c : Bytes} {p : Plan} {i : Input} {m : Method} {n dst pc tag : Nat}

def bounded (p : Plan) (limit : Nat) :=
  (List.range 32).all fun k => decide ((group p k).length ≤ limit)

private theorem length_fee (ms : List Method) (t : Nat) :
    charge Method.tag t ms ≤ 22*ms.length := by
  induction ms with
  | nil => simp [charge]
  | cons m ms ih =>
    rw [charge,List.length_cons]
    split <;> omega

theorem prefixCost (ok : prefixOK c p = true) (limit : bounded p n = true) (i : Input) :
    cost p i ≤ 74 + 22*n := by
  have op : head c p.mode = true :=
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1
  let ms := group p (p.mode.index (sig i))
  have length : ms.length ≤ n :=
    of_decide_eq_true (List.all_eq_true.mp limit _ (List.mem_range.mpr (bound i op)))
  have fee : p.mode.cost ≤ 42 := by cases p.mode <;> simp [Mode.cost]
  have h := Nat.le_trans (length_fee ms (sig i)) (Nat.mul_le_mul_left 22 length)
  change p.mode.cost + groupCost p i ms ≤ _
  unfold groupCost missCost
  dsimp only
  split <;> split <;> (try split) <;> omega

theorem cost_bound (ok : check c p = true) (limit : bounded p n = true) (i : Input) :
    cost p i ≤ 74 + 22*n :=
  prefixCost (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1 limit i

/-- A selector with nonzero final byte already proves at least four bytes
    are present. For argument-free methods only CALLVALUE needs checking. -/
def gate (c : Bytes) (pc n dst : Nat) :=
  sees c pc [.op 0x5b,.op 0x50,.op 0x34] &&
  (if n = 4 then sees c (pc+3) [.lit 1 dst,.op 0x57]
   else sees c (pc+3) [.lit 1 n,.op 0x36,.op 0x10,.op 0x17,.lit 1 dst,.op 0x57])

def body (pc n : Nat) := if n = 4 then pc+6 else pc+11
def gateCost (n : Nat) := if n = 4 then 18 else 29

private theorem start (ok : sees c pc [.op 0x5b,.op 0x50,.op 0x34] = true) :
    Path c i ⟨pc,[tag],[]⟩ 5 ⟨pc+3,[i.value],[]⟩ := by
  simp only [sees,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨a,b,d,_⟩ := ok
  refine Path.first (g := 1) (b := ⟨pc+1,[tag],[]⟩) ?_ (by simp) ?_
  · simp only [step,a]
  refine Path.first (g := 2) (b := ⟨pc+2,[],[]⟩) ?_ (by simp) ?_
  · simp only [step,b]
  refine Path.cons (g := 2) ?_ (by simp) (.refl _)
  simp only [step,d]

theorem checkedLength (h : gate c pc n dst = true) (bad : reject c dst = true)
    (enough : n = 4 → 4 ≤ i.data.length) :
    Path c i ⟨pc,[tag],[]⟩ (gateCost n) ⟨if allowed n i then body pc n else dst,[],[]⟩ := by
  obtain ⟨pre,h⟩ := Bool.and_eq_true_iff.mp h
  have dest := of_decide_eq_true (Bool.and_eq_true_iff.mp bad).2
  by_cases sz : n = 4
  · have full := enough sz
    simp only [sz,gateCost,body,allowed,full,and_true,↓reduceIte] at h ⊢
    simp only [sees,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨a,v⟩,b,_⟩ := h
    refine Path.trans (extra := 13) (start pre) ?_
    refine Path.first (Proof.Steps.push1 a v) (by simp) ?_
    exact .cons (Proof.Steps.conditional b dest) (by simp) (.refl _)
  · simp only [sz,gateCost,body,↓reduceIte] at h ⊢
    simp only [sees,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨a,v⟩,b,d,e,⟨f,u⟩,g,_⟩ := h
    refine Path.trans (extra := 24) (start pre) ?_
    refine Path.first (Proof.Steps.push1 a v) (by simp) ?_
    refine Path.first (g := 2) (b := ⟨pc+6,[i.data.length,n,i.value],[]⟩) ?_ (by simp) ?_
    · simp only [step,b]
    refine Path.first (g := 3) (b := ⟨pc+7,[flag (i.data.length < n),i.value],[]⟩) ?_ (by simp) ?_
    · simp only [step,d]
    refine Path.first (g := 3) (b := ⟨pc+8,[flag (i.data.length < n) ||| i.value],[]⟩) ?_ (by simp) ?_
    · simp only [step,e]
    refine Path.first (Proof.Steps.push1 f u) (by simp) ?_
    refine Path.first (Proof.Steps.conditional g dest) (by simp) ?_
    have clean : flag (i.data.length < n) ||| i.value = 0 ↔ allowed n i := by
      simp [allowed,Nat.or_eq_zero_iff,flag,and_comm]
    simp only [clean]
    exact .refl _

theorem guarded (h : gate c pc n dst = true) (bad : reject c dst = true)
    (full : 4 ≤ i.data.length) :
    Path c i ⟨pc,[tag],[]⟩ (gateCost n) ⟨if allowed n i then body pc n else dst,[],[]⟩ :=
  checkedLength h bad (fun _ => full)

theorem gated (ok : check c p = true) (member : m ∈ p.methods)
    (op : gate c m.pc n dst = true) (bad : reject c dst = true)
    (eq : sig i = m.tag) (e : Storage.Env) (s : Storage.State) :
    Storage.Plain c i e {} s (cost p i + gateCost n)
      ⟨if allowed n i then body m.pc n else dst,[],[]⟩ s :=
  Storage.Path.ofPure ((enter ok member eq).trans
    (guarded op bad (longEnough ok ((selected ok).mpr ⟨member,eq⟩))))

end FormalEVM.IR.Bucket

