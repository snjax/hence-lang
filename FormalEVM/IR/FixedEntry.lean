import FormalEVM.IR.GatedBucket
import FormalEVM.DSL.Fixed.Core
import FormalEVM.EVM.Keccak

/-! Fixed-width ABI products with a shared transient gate. The table checks
    canonical signatures AND the wire width of each product. Value and length
    are checked before decoding addresses, bools and signed indices. -/
namespace FormalEVM.IR.FixedEntry
open EVM DSL.Fixed World.Execution
set_option maxHeartbeats 900000

def tag (h : Header) := methodID h.canonical
def shape (h : Header) := (tag h,h.size)
abbrev Row := Bucket.Method × Nat
def wire (r : Row) := (r.1.tag,r.2)

structure Checked (c : Bytes) (plan : Bucket.Plan) (headers : List Header) (rows : List Row) : Prop where
  router : GatedBucket.check c plan = true
  closed : plan.fallback = none
  layout : rows.map Prod.fst = plan.methods
  covers : (headers.map shape).Perm (rows.map wire)
  gates : rows.all (fun r => Bucket.gate c r.1.pc r.2 (GatedBucket.rejectPC plan)) = true

variable {c : Bytes} {plan : Bucket.Plan} {hs : List Header} {rows : List Row}
    {h : Header} {i : Input} {j : State} {f : World.Frame}

theorem Checked.binding (ok : Checked c plan hs rows) (mem : h ∈ hs) :
    ∃ m ∈ plan.methods, tag h = m.tag ∧
      Bucket.gate c m.pc h.size (GatedBucket.rejectPC plan) = true := by
  have eq := ok.covers.mem_iff.mp (List.mem_map_of_mem (f := shape) mem)
  obtain ⟨⟨m,n⟩,member,e⟩ := List.mem_map.mp eq
  have q : m.tag = tag h ∧ n = h.size := Prod.mk.inj e
  obtain ⟨same,rfl⟩ := q
  exact ⟨m,ok.layout ▸ List.mem_map_of_mem (f := Prod.fst) member,same.symm,
    List.all_eq_true.mp ok.gates _ member⟩

theorem Checked.tags (ok : Checked c plan hs rows) :
    (hs.map tag).Perm (plan.methods.map Bucket.Method.tag) := by
  have h := ok.covers.map Prod.fst
  rw [← ok.layout,List.map_map]
  rw [List.map_map,List.map_map] at h
  exact h

theorem Checked.distinct (ok : Checked c plan hs rows) : (hs.map tag).Nodup :=
  ok.tags.nodup_iff.mpr (GatedBucket.distinct ok.router).1

theorem Checked.absent (ok : Checked c plan hs rows) :
    Bucket.select plan i = none ↔ ∀ d ∈ hs, Region.sig i ≠ tag d := by
  rw [GatedBucket.absent_iff]
  constructor
  · intro miss d member
    obtain ⟨m,entry,e,_⟩ := ok.binding member
    exact fun hit => miss m entry (hit.trans e)
  · intro miss m entry
    have a := ok.tags.mem_iff.mpr (List.mem_map_of_mem (f := Bucket.Method.tag) entry)
    obtain ⟨d,member,e⟩ := List.mem_map.mp a
    exact fun hit => miss d member (hit.trans e.symm)

theorem Checked.unknown (ok : Checked c plan hs rows)
    (code : j.ledger.code f.codeAt = c) (native : World.Calls.precompile f.codeAt = false)
    (free : j.ledger.state.transient f.owner 0 = 0)
    (miss : ∀ d ∈ hs, Region.sig (World.Pure.input f) ≠ tag d) :
    run j f = if f.gas < GatedBucket.fee plan f + 5 then some ⟨j,.exception,0,[]⟩
      else some ⟨j,.reverted [],f.gas - (GatedBucket.fee plan f + 5),[]⟩ :=
  GatedBucket.denied ok.router code native free (ok.absent.mpr miss) (.inr ok.closed)

def fee (p : Bucket.Plan) (f : World.Frame) (h : Header) :=
  115 + (GatedBucket.cost p (World.Pure.input f) + Bucket.gateCost h.size)

theorem Checked.enter (ok : Checked c plan hs rows)
    (code : j.ledger.code f.codeAt = c) (free : j.ledger.state.transient f.owner 0 = 0)
    (mem : h ∈ hs) (hit : Region.sig (World.Pure.input f) = tag h) :
    ∃ m ∈ plan.methods, tag h = m.tag ∧
      Gate.Linear (start j f) (fee plan f h)
        (next (start j f) (fee plan f h)
          ⟨if Region.allowed h.size (World.Pure.input f) then Bucket.body m.pc h.size
            else GatedBucket.rejectPC plan,[],[]⟩ j) := by
  obtain ⟨m,member,eq,guard⟩ := ok.binding mem
  have sig := hit.trans eq
  have chosen := (GatedBucket.selected (i := World.Pure.input f) ok.router).mpr ⟨member,sig⟩
  exact ⟨m,member,eq,GatedBucket.prepend ok.router code free
    ((GatedBucket.enter ok.router member sig).trans
      (Bucket.guarded guard (GatedBucket.deny ok.router) (GatedBucket.longEnough ok.router chosen)))⟩

theorem Checked.malformed (ok : Checked c plan hs rows)
    (code : j.ledger.code f.codeAt = c) (native : World.Calls.precompile f.codeAt = false)
    (free : j.ledger.state.transient f.owner 0 = 0)
    (mem : h ∈ hs) (hit : Region.sig (World.Pure.input f) = tag h)
    (bad : ¬Region.allowed h.size (World.Pure.input f)) :
    run j f = if f.gas < fee plan f h + 5 then some ⟨j,.exception,0,[]⟩
      else some ⟨j,.reverted [],f.gas - (fee plan f h + 5),[]⟩ := by
  obtain ⟨m,member,eq,guard⟩ := ok.binding mem
  have sig := hit.trans eq
  have chosen := (GatedBucket.selected (i := World.Pure.input f) ok.router).mpr ⟨member,sig⟩
  have check := Bucket.guarded (tag := m.tag) guard (GatedBucket.deny ok.router)
    (GatedBucket.longEnough ok.router chosen)
  simp only [bad,↓reduceIte] at check
  have deny := (GatedBucket.installed ok.router).deny
  have tail := deny.path (World.Pure.input f) [] [] (by decide)
  have path := GatedBucket.prepend ok.router code free
    (((GatedBucket.enter ok.router member sig).trans check).trans tail)
  rw [← Nat.add_assoc] at path
  rw [World.Execution.run,native]
  simp only [Bool.false_eq_true,↓reduceIte]
  split
  · exact path.low (by assumption) j
  next enough =>
    refine Eq.trans (path.paid (Nat.le_of_not_lt enough) j) ?_
    let q := next (start j f) (fee plan f h + 5) ⟨GatedBucket.rejectPC plan+3,[0,0],[]⟩ j
    have done : EVM.step (image q) (World.Pure.input q.env) q.cpu = .halt 0 true [] := by
      change EVM.step (j.ledger.code f.codeAt) _ ⟨GatedBucket.rejectPC plan+3,[0,0],[]⟩ = _
      simp only [code,EVM.step,deny.revert]
      rfl
    exact halt (halt_pure (p := q) done (Nat.zero_le _)) j

end FormalEVM.IR.FixedEntry
