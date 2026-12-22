import Hence.Proof.Fees
import Hence.IR.Region

namespace Hence.IR
open EVM

/-- A cut point hides the size of its symbolic gas expression. Both exact
    cost and the SSTORE stipend threshold survive composition. The initial
    frame can follow a prefix such as the exchange's transient lock check. -/
def ReachedFrom (origin : Frame) (c : Bytes) (i : Input) (e : Storage.Env) (s : Storage.State)
    (cap : Nat) (f : Frame) (t : Storage.State) : Prop :=
  ∃ cost need, Storage.Path c i e origin s cost need f t ∧ need ≤ cap

/-- An exact gas threshold and charge for this execution, independent of the
    amount supplied. Failed calls roll back all four components of State. -/
def FinishedFrom (origin : Frame) (c : Bytes) (i : Input) (e : Storage.Env) (s : Storage.State)
    (cap : Nat) (rev : Bool) (data : Bytes) (t : Storage.State) : Prop :=
  ∃ cost need, cost ≤ need ∧ need ≤ cap ∧ ∀ gas,
    Storage.drive c i e s (gas+1) gas origin s = if gas < need then (.exception,s)
      else (.done rev data (gas-cost),t)

abbrev Reached := ReachedFrom {}
abbrev Finished := FinishedFrom {}

namespace ReachedFrom

variable {c : Bytes} {i : Input} {e : Storage.Env} {s t u : Storage.State}
  {origin f g : Frame} {cap bound cost need : Nat}

theorem start (p : Storage.Plain c i e origin s cost f t) (h : cost ≤ cap) :
    ReachedFrom origin c i e s cap f t := ⟨cost,cost,p,h⟩

theorem relax (p : ReachedFrom origin c i e s cap f t) (h : cap ≤ bound) :
    ReachedFrom origin c i e s bound f t := by
  obtain ⟨a,b,path,small⟩ := p
  exact ⟨a,b,path,Nat.le_trans small h⟩

theorem trans (p : ReachedFrom origin c i e s cap f t) (q : Storage.Path c i e f t cost need g u)
    (h : need ≤ bound) : ReachedFrom origin c i e s (cap+bound) g u := by
  obtain ⟨a,b,path,small⟩ := p
  have le := path.cost_le_need
  exact ⟨_,_,path.trans q,by omega⟩

theorem fixed (p : ReachedFrom origin c i e s cap f t) (q : Storage.Plain c i e f t cost g u) :
    ReachedFrom origin c i e s (cap+cost) g u := p.trans q .refl

variable {pc k v : Nat} {xs : List Nat} {m : Bytes}

theorem load (p : ReachedFrom origin c i e s cap ⟨pc,k::xs,m⟩ t)
    (op : (c[pc]?.getD 0).toNat = 0x54) (lim : xs.length < 1024) :
    ReachedFrom origin c i e s (cap+2100) ⟨pc+1,t.current k::xs,m⟩ (t.touch k) :=
  p.trans (Storage.loadStep op lim) (Storage.readBound _)

theorem store (p : ReachedFrom origin c i e s cap ⟨pc,k::v::xs,m⟩ t)
    (op : (c[pc]?.getD 0).toNat = 0x55) (ok : e.static = false) (lim : xs.length ≤ 1024) :
    ReachedFrom origin c i e s (cap+22100) ⟨pc+1,xs,m⟩ (t.store e k v) :=
  p.trans (Storage.writeStep op ok lim) (Nat.max_le.mpr ⟨by decide,Storage.writeBound _ _ _ _⟩)

theorem fail (p : ReachedFrom origin c i e s cap f t)
    (h : Storage.step c i e f t = .exception) :
    ∀ gas, Storage.drive c i e s (gas+1) gas origin s = (.exception,s) := by
  obtain ⟨_,_,path,_⟩ := p
  have tail : ∀ n x, x < n → Storage.drive c i e s n x f t = (.exception,s) := by
    rintro (_|n) x hx
    · omega
    · rw [Storage.drive,h]
  intro gas
  rw [path.drive_to (Nat.lt_succ_self _) (fun _ => (.exception,s)) tail, ite_self]

theorem staticWrite (p : ReachedFrom origin c i e s cap ⟨pc,k::v::xs,m⟩ t)
    (op : (c[pc]?.getD 0).toNat = 0x55) (bad : e.static = true) :
    ∀ gas, Storage.drive c i e s (gas+1) gas origin s = (.exception,s) :=
  p.fail (Storage.staticWrite op bad)

theorem halt {rev : Bool} {data : Bytes} (p : ReachedFrom origin c i e s cap f t)
    (h : Storage.step c i e f t = .halt 0 rev data) (room : cap ≤ bound) :
    FinishedFrom origin c i e s bound rev data (if rev then s else t) := by
  obtain ⟨a,b,path,small⟩ := p
  refine ⟨a,b,path.cost_le_need,Nat.le_trans small room,fun gas => ?_⟩
  rw [path.terminal h (Nat.lt_succ_self _), Nat.add_zero, Nat.max_eq_left path.cost_le_need]

theorem abortPath (arm : Region.reject c pc = true) (lim : xs.length ≤ 1022) :
    Storage.Plain c i e ⟨pc,xs,m⟩ t 5 ⟨pc+3,0::0::xs,m⟩ t ∧
    Storage.step c i e ⟨pc+3,0::0::xs,m⟩ t = .halt 0 true [] := by
  simp only [Region.reject,Region.sees,Bool.and_eq_true,decide_eq_true_eq] at arm
  obtain ⟨⟨a,b,d,h,_⟩,_⟩ := arm
  have q : Path c i ⟨pc,xs,m⟩ 5 ⟨pc+3,0::0::xs,m⟩ := by
    refine Path.first (g := 1) (b := ⟨pc+1,xs,m⟩) ?_ (by simp; omega) ?_
    · simp only [step,a]
    refine Path.first (g := 2) (b := ⟨pc+2,0::xs,m⟩) ?_ (by simp; omega) ?_
    · simp only [step,b]
    refine Path.first (g := 2) (b := ⟨pc+3,0::0::xs,m⟩) ?_ (by simp; omega) (.refl _)
    simp only [step,d]
  have stop : step c i ⟨pc+3,0::0::xs,m⟩ = .halt 0 true [] := by
    simp only [step,h]
    simp [expand,slice]
  exact ⟨Storage.Path.ofPure q,Storage.step_halt stop⟩

/-- REVERT is valid after writes, with a nonempty stack and scratch memory. -/
theorem abort (p : ReachedFrom origin c i e s cap ⟨pc,xs,m⟩ t)
    (arm : Region.reject c pc = true) (lim : xs.length ≤ 1022) (room : cap+5 ≤ bound) :
    FinishedFrom origin c i e s bound true [] s := by
  have q := abortPath (i := i) (e := e) (t := t) (m := m) arm lim
  exact (p.fixed q.1).halt q.2 room

end ReachedFrom

namespace Reached
export ReachedFrom (start)
end Reached

end Hence.IR
