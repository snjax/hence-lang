import Hence.IR.FixedEntry
import Hence.World.TailBody

/-! Public noninterference obligation over arbitrary runtime calldata. The
prefix may itself have a suffix, a dirty argument or a nonzero call value.
The comparison is made with equal entry gas, including the low gas paths. -/
namespace Hence.IR.FixedEntry
open EVM DSL.Fixed World.Execution
set_option maxHeartbeats 1500000
set_option maxRecDepth 12000

def TailIndependent (code : Bytes) (headers : List Header) : Prop :=
  ∀ {j : State} {f : World.Frame} {h : Header}, j.ledger.code f.codeAt = code →
    h ∈ headers → read 4 f.data = methodID h.canonical → h.size ≤ f.data.length →
    ∀ suffix : Bytes, run j f = run j {f with data := f.data ++ suffix}

def checkedBodies (code : Bytes) (rows : List Row) (fuel : Nat) :=
  rows.all fun r => TailCheck.check code r.2 fuel (Bucket.body r.1.pc r.2) []

variable {guarded : Bool} {c : Bytes} {plan : Bucket.Plan} {hs : List Header} {rows : List Row}
    {h : Header} {j : State} {f : World.Frame} {m : Bucket.Method}

private def landing (plan : Bucket.Plan) (h : Header) (m : Bucket.Method)
    (guarded : Bool) (v : Nat) :=
  if v = 0 then Bucket.body m.pc h.size else GatedBucket.rejectPC plan guarded

private theorem route (ok : Checked c plan hs rows guarded)
    (code : j.ledger.code f.codeAt = c)
    (free : guarded = true → j.ledger.state.transient f.owner 0 = 0)
    (mem : m ∈ plan.methods) (hit : read 4 f.data = m.tag)
    (gate : FixedEntry.gate guarded c plan m h.size = true) (full : h.size ≤ f.data.length) :
    Gate.Linear (start j f) (fee plan f h guarded)
      (next (start j f) (fee plan f h guarded) ⟨landing plan h m guarded f.value,[],[]⟩ j) := by
  have four : 4 ≤ f.data.length := Nat.le_trans (Nat.le_add_right _ _) full
  have path := ok.path (i := World.Pure.input f) (h := h) mem hit gate
  simp only [remaining,Region.allowed,World.Pure.input,four,full,and_true,true_or,↓reduceIte] at path
  cases guarded
  · subst c
    unfold fee
    rw [show GatedBucket.gateFee false = 0 from rfl,Nat.zero_add]
    exact Gate.Linear.pure (p := start j f) path
  · exact GatedBucket.prependAt ok.router code (free rfl) path

private theorem fee_eq (p : Bucket.Plan) (bs : Bytes) (full : 4 ≤ f.data.length) :
    fee p {f with data := f.data ++ bs} h guarded = fee p f h guarded := by
  have large : 4 ≤ (f.data ++ bs).length := by rw [List.length_append]; omega
  simp only [fee,charge_eq,GatedBucket.cost,Bucket.groupCost,GatedLinear.cost,
    World.Pure.input,Region.sig,Region.readAppend bs full,full,large,true_or,↓reduceIte]
  rfl

def sites (rows : List Row) : List (Nat × Nat) :=
  rows.map fun r => (r.2, Bucket.body r.1.pc r.2)

theorem Checked.suffixes (ok : Checked c plan hs rows guarded)
    (body : ∀ site ∈ sites rows, Tail.Body c site.1 site.2) : TailIndependent c hs := by
  intro j f h code mem hit full bs
  let g := {f with data := f.data ++ bs}
  by_cases native : World.Calls.precompile f.codeAt = false
  · by_cases free : guarded = true → j.ledger.state.transient f.owner 0 = 0
    · obtain ⟨⟨m,n⟩,member,e⟩ := List.mem_map.mp
        (ok.covers.mem_iff.mp (List.mem_map_of_mem (f := shape) mem))
      have q : m.tag = tag h ∧ n = h.size := Prod.mk.inj e
      obtain ⟨same,rfl⟩ := q
      have method : m ∈ plan.methods := ok.layout ▸ List.mem_map_of_mem (f := Prod.fst) member
      have gate := List.all_eq_true.mp ok.gates _ member
      have tagEq : read 4 f.data = m.tag := hit.trans same.symm
      have four : 4 ≤ f.data.length := Nat.le_trans (Nat.le_add_right _ _) full
      have tagG : read 4 g.data = m.tag := (Region.readAppend bs four).trans tagEq
      have fullG : h.size ≤ g.data.length := by simp only [g,List.length_append]; omega
      have a := route (h := h) (f := f) ok code free method tagEq gate full
      have b := route (h := h) (f := g) ok code free method tagG gate fullG
      rw [show fee plan g h guarded = fee plan f h guarded from fee_eq plan bs four] at b
      change run j f = run j g
      rw [World.Execution.run,World.Execution.run,native]
      change eval j (start j f) = eval j (start j g)
      by_cases valid : f.value = 0
      · simp only [show g.value = f.value from rfl,landing,valid,↓reduceIte] at a b
        by_cases paid : fee plan f h guarded ≤ f.gas
        · rw [a.paid paid,b.paid paid]
          have good : Tail.Body c h.size (Bucket.body m.pc h.size) :=
            body _ (List.mem_map_of_mem (f := fun r : Row => (r.2,Bucket.body r.1.pc r.2)) member)
          exact good (p := next (start j f) (fee plan f h guarded)
            ⟨Bucket.body m.pc h.size,[],[]⟩ j) code rfl full j bs
        · rw [a.low (Nat.lt_of_not_ge paid),b.low (Nat.lt_of_not_ge paid)]; rfl
      · simp only [show g.value = f.value from rfl,landing,valid,↓reduceIte] at a b
        have deny := GatedBucket.rejection ok.router
        rw [← code] at deny
        let stopped (x : World.Frame) := next (start j x) (fee plan f h guarded)
          ⟨GatedBucket.rejectPC plan guarded,[],[]⟩ j
        exact (Gate.Deny.linear (q := stopped f) (d := GatedBucket.rejectPC plan guarded)
          (s := []) (m := []) deny a rfl (by decide) j).trans
          (Gate.Deny.linear (q := stopped g) (d := GatedBucket.rejectPC plan guarded)
            (s := []) (m := []) deny b rfl (by decide) j).symm
    · have enabled : guarded = true := by cases guarded <;> simp_all
      have busy : Gate.locked j f.owner := fun eq => free (fun _ => eq)
      subst guarded
      have installed := GatedBucket.installed ok.router
      rw [← code] at installed
      exact (installed.run_locked (f := f) native busy).trans
        (installed.run_locked (f := g) native busy).symm
  · have yes : World.Calls.precompile f.codeAt = true := by cases v : World.Calls.precompile f.codeAt <;> simp_all
    simp only [World.Execution.run,yes,↓reduceIte]

theorem Checked.tails {fuel : Nat} (ok : Checked c plan hs rows guarded)
    (body : checkedBodies c rows fuel = true) : TailIndependent c hs := by
  apply ok.suffixes
  intro site mem
  obtain ⟨r,member,rfl⟩ := List.mem_map.mp mem
  intro p code pc full j bs
  have pass := List.all_eq_true.mp body _ member
  apply Tail.checked j bs (size := r.2) (fuel := fuel) (xs := [])
  · rw [code,pc]
    exact pass
  · simp [TailCheck.Fits]
  · exact full

end Hence.IR.FixedEntry
