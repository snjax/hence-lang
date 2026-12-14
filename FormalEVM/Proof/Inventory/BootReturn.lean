import FormalEVM.Proof.Inventory.BootLiteral

/- The copy source points just after RETURN. Both its immediate and the
   entire runtime suffix are checked against the proposed constructor. -/
namespace FormalEVM.Proof.Inventory.Boot
open EVM IR.Region

def offset (pc n : Nat) :=
  let short := advance pc n + 7
  if short < 256 then short else short + 1

def copyPC (pc n : Nat) := advance (advance pc n + 1) (offset pc n)

def trailer (c rt : Bytes) (pc : Nat) :=
  let n := rt.length
  let p := copyPC pc n
  literal c pc n &&
  sees c (advance pc n) [.op 0x80] &&
  literal c (advance pc n + 1) (offset pc n) &&
  sees c p [.op 0x5f,.op 0x39,.op 0x5f,.op 0xf3] &&
  decide (offset pc n = p+4) && decide (c.drop (offset pc n) = rt)

def copyFee (n : Nat) := 3 + 3*words n + expand [] 0 n
def returnFee (n : Nat) := pushFee n + 3 + 3 + (2 + (copyFee n + 2))

variable {c rt : Bytes} {pc n src : Nat} {i : Input}

private theorem copied (h : c.drop src = rt) :
    put [] 0 (slice c src rt.length) = rt := by
  simp [slice,h,put]

private theorem returned (rt : Bytes) :
    expand rt 0 rt.length = 0 ∧ slice rt 0 rt.length = rt := by
  simp [expand,slice]

private theorem copyPath (suffix : c.drop src = rt)
    (a : (c[pc]?.getD 0).toNat = 0x5f)
    (b : (c[pc+1]?.getD 0).toNat = 0x39)
    (d : (c[pc+2]?.getD 0).toNat = 0x5f) :
    Path c i ⟨pc,[src,rt.length,rt.length],[]⟩ (2+(copyFee rt.length+2))
      ⟨pc+3,[0,rt.length],rt⟩ := by
  refine Path.cons (g := 2) (b := ⟨pc+1,[0,src,rt.length,rt.length],[]⟩) ?_ (by simp) ?_
  · simp only [step,a]
  refine Path.cons (g := copyFee rt.length) (b := ⟨pc+2,[rt.length],rt⟩) ?_
    ⟨by unfold copyFee; omega,by simp⟩ ?_
  · simp only [step,b,copied suffix]
    rfl
  refine Path.first (g := 2) ?_ (by simp) (.refl _)
  simp only [step,d]

theorem copy (h : trailer c rt pc = true) (i : Input) :
    Path c i ⟨pc,[],[]⟩ (returnFee rt.length)
      ⟨copyPC pc rt.length + 3,[0,rt.length],rt⟩ ∧
    step c i ⟨copyPC pc rt.length + 3,[0,rt.length],rt⟩ = .halt 0 false rt := by
  simp only [trailer,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨len,dup⟩,off⟩,ops⟩,_⟩,suffix⟩ := h
  simp only [sees,Bool.and_eq_true,decide_eq_true_eq] at ops dup
  obtain ⟨a,b,d,f,_⟩ := ops
  constructor
  · have first := push (i := i) len (xs := []) (by decide)
    have twice : Path c i ⟨advance pc rt.length,[rt.length],[]⟩ 3
        ⟨advance pc rt.length+1,[rt.length,rt.length],[]⟩ := by
      refine Path.first (g := 3) ?_ (by simp) (.refl _)
      simp only [step,dup.1]
      rfl
    have p := push (i := i) off (xs := [rt.length,rt.length]) (by simp)
    have nz : offset pc rt.length ≠ 0 := by dsimp only [offset]; split <;> omega
    rw [pushFee,ite_eq_right nz] at p
    exact ((first.trans twice).trans p).trans (copyPath suffix a b d)
  · simp only [step,f,(returned rt).1,(returned rt).2]

end FormalEVM.Proof.Inventory.Boot
