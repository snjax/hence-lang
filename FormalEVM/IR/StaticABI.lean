import FormalEVM.IR.BucketGate
import FormalEVM.DSL.Semantics
import FormalEVM.EVM.Keccak

namespace FormalEVM.IR.StaticABI
open EVM

/-- Each parameter occupies one ABI word. Extra trailing data is permitted.
    The method list, signatures and actual selectors are matched independently
    of the proposer of the routing table. -/
def args (d : DSL.Method) (i : Input) :=
  (List.range d.inputs.length).map fun j => read 32 (i.data.drop (4+32*j))

def size (d : DSL.Method) := 4 + 32*d.inputs.length

def Decodes (d : DSL.Method) (i : Input) : Prop :=
  Region.sig i = methodID d.toSignature.canonical ∧
  Region.allowed (size d) i ∧ d.toSignature.accepts (args d i) = true

structure Table (α : Type) (c : Bytes) where
  rows : List α
  entry : α → Bucket.Method
  method : α → DSL.Method
  plan : Bucket.Plan
  complete : ∀ m, m ∈ rows
  contents : plan.methods = rows.map entry
  injective : ∀ m n, entry m = entry n → m = n
  selectors : ∀ m, methodID (method m).toSignature.canonical = (entry m).tag
  checked : Bucket.check c plan = true
  bounded : Bucket.bounded plan 6 = true
  closed : plan.fallback = none
  reject : Region.reject c 48 = true
  gates : ∀ m, Bucket.gate c (entry m).pc (size (method m)) 48 = true

namespace Table
variable {α : Type} {c : Bytes} (r : Table α c) {i : Input} {m n : α}

def pc (m : α) := Bucket.body (r.entry m).pc (size (r.method m))

theorem member (m : α) : r.entry m ∈ r.plan.methods := by
  rw [r.contents]
  exact List.mem_map_of_mem (r.complete m)

theorem hit (ok : Decodes (r.method m) i) : Region.sig i = (r.entry m).tag :=
  ok.1.trans (r.selectors m)

theorem unique (a : Decodes (r.method m) i) (b : Decodes (r.method n) i) : m = n := by
  apply r.injective
  have l := (Bucket.selected r.checked).mpr ⟨r.member m,r.hit a⟩
  have k := (Bucket.selected r.checked).mpr ⟨r.member n,r.hit b⟩
  exact Option.some.inj (l.symm.trans k)

private theorem pass (h : Region.sig i = (r.entry m).tag) (e : Storage.Env) (s : Storage.State) :
    Reached c i e s 235
      ⟨if Region.allowed (size (r.method m)) i then r.pc m else 48,[],[]⟩ s := by
  apply Reached.start (Bucket.gated r.checked (r.member m) (r.gates m) r.reject h e s)
  have b := Bucket.cost_bound r.checked r.bounded i
  unfold Bucket.gateCost
  split <;> omega

theorem start (h : Decodes (r.method m) i) (e : Storage.Env) (s : Storage.State) :
    Reached c i e s 235 ⟨r.pc m,[],[]⟩ s := by
  have p := r.pass (r.hit h) e s
  rwa [ite_eq_left h.2.1] at p

/-- Only the type-specific argument guards remain to discharge. -/
theorem malformedBounded {limit : Nat} (upper : 300 ≤ limit) (bad : ∀ m, ¬Decodes (r.method m) i) (e : Storage.Env) (s : Storage.State)
    (types : ∀ m, (r.method m).toSignature.accepts (args (r.method m) i) ≠ true →
      Reached c i e s 235 ⟨r.pc m,[],[]⟩ s →
      Finished c i e s limit true [] s) : Finished c i e s limit true [] s := by
  by_cases seen : ∃ m, Region.sig i = (r.entry m).tag
  · obtain ⟨m,h⟩ := seen
    have path := r.pass h e s
    by_cases a : Region.allowed (size (r.method m)) i
    · rw [ite_eq_left a] at path
      exact types m (fun ok => bad m ⟨h.trans (r.selectors m).symm,a,ok⟩) path
    rw [ite_eq_right a] at path
    exact path.abort r.reject (by simp) (by omega)
  have miss : Bucket.select r.plan i = none := by
    apply Bucket.absent_iff.mpr
    intro entry mem eq
    rw [r.contents] at mem
    obtain ⟨m,_,rfl⟩ := List.mem_map.mp mem
    exact seen ⟨m,eq⟩
  have path := Bucket.refused r.checked miss (.inr r.closed)
  simp only [Bucket.rejectPC,r.closed,Option.isSome_none,Bool.false_eq_true,
    ↓reduceIte,Bucket.miss] at path
  have cap : Bucket.cost r.plan i ≤ 206 := Bucket.cost_bound r.checked r.bounded i
  have p := Reached.start (e := e) (s := s) (Storage.Path.ofPure path) cap
  exact p.abort r.reject (by simp) (by omega)

theorem malformed (bad : ∀ m, ¬Decodes (r.method m) i) (e : Storage.Env) (s : Storage.State)
    (types : ∀ m, (r.method m).toSignature.accepts (args (r.method m) i) ≠ true →
      Reached c i e s 235 ⟨r.pc m,[],[]⟩ s →
      Finished c i e s 300 true [] s) : Finished c i e s 300 true [] s :=
  r.malformedBounded (by decide) bad e s types

end Table
end FormalEVM.IR.StaticABI
