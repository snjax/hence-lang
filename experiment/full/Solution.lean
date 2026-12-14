import full.SearchProof

namespace Proof.Search
open Curve3Pool Proof.Curve
open Curve3Pool.Field
set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

def zOf (p : Pool) (q : Request) :=
  normalized p ⟨(3-q.i.val-q.j.val)%3, Nat.mod_lt _ (by decide)⟩

-- Five 32-byte input words. No rounding, fees or algorithm in the ABI binding.
def args (p : Pool) (q : Request) (d : Dispatch.Input) :=
  d.size = 160 ∧ d.value = 0 ∧ d.load 0 = q.ann ∧
  d.load 32 = normalized p q.i ∧ d.load 64 = normalized p q.j ∧
  d.load 96 = zOf p q ∧ d.load 128 = normalized p q.i + q.received * unit q.i

def ready (p : Pool) (q : Request) :=
  Domain q.ann (normalized p q.i) (normalized p q.j) (zOf p q)
    (normalized p q.i + q.received * unit q.i)

theorem solves (p : Pool) (q : Request) (e : AMM.Frame) (s : AMM.Store)
    (ne : q.i ≠ q.j) (domain : ready p q) (abi : args p q e.d) :
    ∃ d v g, VM.invoke e s = .ok s [d,v] [] ∧ price p q d v g := by
  obtain ⟨size,value,a,x,y,z,w⟩ := abi
  have u : VM.params e.d := by
    unfold VM.params
    rw [a,x,y,z,w]
    exact domain
  obtain ⟨execution,valid,le⟩ := VM.fromPC0 e s size value u
  let r := VM.candidate e.d
  change Guard.valid r at valid
  simp only [Guard.valid,Bool.and_eq_true] at valid
  obtain ⟨⟨b,before⟩,after⟩ := valid
  have hd := (of_decide_eq_true b).2.2.2.2.2.2.2
  change check (e.d.load 0) (e.d.load 32) (e.d.load 64) (e.d.load 96) r.d at before
  change check (e.d.load 0) (e.d.load 128) r.v (e.d.load 96) r.d at after
  rw [a,x,y,z] at before
  rw [a,w,z] at after
  change r.v+1 ≤ e.d.load 64 at le
  rw [y] at le
  exact ⟨r.d,r.v,normalized p q.j-r.v-1,execution,ne,hd,certified hd before,
    certified hd after,by omega⟩

-- Settlement here is the relational specification. The standalone module
-- only computes the two witnesses, and does not make token transfers.
theorem realizable (p : Pool) (q : Request) (e : AMM.Frame) (s : AMM.Store)
    (ne : q.i ≠ q.j) (domain : ready p q) (abi : args p q e.d)
    (hf : q.fee ≤ _root_.Curve.feeBase) (ha : q.adminFee ≤ _root_.Curve.feeBase) :
    ∃ d v g quoted paid,
      VM.invoke e s = .ok s [d,v] [] ∧ price p q d v g ∧ quote p q quoted ∧
      paid ≤ quoted ∧ quoted ≤ paid+1 ∧
      (q.minimum ≤ paid → ∃ t, fill p q paid t) := by
  obtain ⟨d,v,g,run,h⟩ := solves p q e s ne domain abi
  obtain ⟨feesOk,view,lo,hi⟩ := exactFees g _ _ (unit q.j) hf ha (by unfold unit; split <;> decide)
  refine ⟨d,v,g,_,_,run,h,⟨d,v,g,h,view⟩,lo,hi,?_⟩
  intro enough
  have budget : g+1 ≤ normalized p q.j := by have := h.2.2.2.2; omega
  obtain ⟨t,ledger,_⟩ := oneSettlement p _ _ q.received _ _ _ _ _ ne feesOk budget
  exact ⟨t,enough,d,v,g,_,h,feesOk,ledger⟩

-- The very imbalanced case from Reject.lean has an admissible alternative.
theorem extreme :
    Domain 6000 (10^23) (10^18) (10^12) (11*10^22) ∧
    let r := answer 6000 (10^23) (10^18) (10^12) (11*10^22)
    r.d = 200521962036052966565 ∧ r.v = 826297437183475884 ∧ Guard.valid r ∧
    _root_.Curve.quote (10^18-r.v-1) 4000000 1 + 7 = 173633081791397513 := by
  constructor
  · refine ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,
      by decide,10^18,by decide,by decide,by decide⟩
  · decide +kernel
end Proof.Search
