import FormalEVM.IR.Auto.Surface
import FormalEVM.IR.Auto.Trace

namespace FormalEVM.IR.Auto.Surface
open EVM DSL.Fixed WP
set_option maxHeartbeats 1200000

/-- The storage projection is part of the specification. It is independent
of the lifter. Its equality to the declared endpoints is checked separately. -/
structure FieldRead (σ : Type) where
  name : String
  slot : Nat
  kind : Atom
  count : Option Nat
  get : σ → Nat → Nat

variable {σ : Type} {a : σ} {c : Bytes} {s : Storage.State} {i : Input}
    {row : FieldRead σ} {layout : List (FieldRead σ)} {tr : Trace}

def scalar (name : String) (slot : Nat) (kind : Atom) (get : σ → Nat) : FieldRead σ :=
  ⟨name,slot,kind,none,fun a _ => get a⟩
def array (name : String) (slot n : Nat) (kind : Atom) (get : σ → Nat → Nat) : FieldRead σ :=
  ⟨name,slot,kind,some n,get⟩

def FieldRead.endpoint (r : FieldRead σ) : Endpoint σ :=
  match r.count with
  | none => query r.name [] r.kind fun a _ => show Flow Nat from pure (r.get a 0)
  | some n => query r.name [.scalar .uint] r.kind fun a _ k => show Flow Nat from do
    require (k < n)
    return r.get a k

def Represents (l : List (FieldRead σ)) (a : σ) (s : Storage.State) :=
  ∀ r ∈ l, ∀ k, k < r.count.getD 1 →
    s.current (r.slot+k) = r.get a k ∧ r.kind.accepts (r.get a k) = true

def arg (i : Input) := words i 4

def fetch (s : Storage.State) (Q : Post) (k : Nat) :=
  Q false (write 32 (s.current k)) (s.touch k)

def wanted (r : FieldRead σ) (s : Storage.State) (x : Nat) (Q : Post) :=
  match r.count with
  | none => fetch s Q r.slot
  | some n => if x < n then fetch s Q (r.slot + x) else Q true [] s

private theorem scalar_ok {kind : Atom} {name : String} {get : σ → Nat → Nat}
    {ctx : Context} (valid : kind.accepts (get a 0) = true) :
    (query name [] kind (fun b _ => show Flow Nat from pure (get b 0))).admit a ctx [] =
      .done {state := a, values := [get a 0]} := by
  simp [Endpoint.admit,query,Header.accepts,Header.layout,DSL.Fixed.accepts,applyArgs,
    require,valid,Bind.bind,Pure.pure,Flow.bind]

private theorem array_ok {kind : Atom} {name : String} {get : σ → Nat → Nat}
    {ctx : Context} {x n : Nat} (word : Atom.uint.accepts x = true)
    (valid : x < n → kind.accepts (get a x) = true) :
    (query name [.scalar .uint] kind (fun b _ k => show Flow Nat from do require (k < n); pure (get b k))).admit a ctx [x] =
      if x < n then .done {state := a, values := [get a x]} else .fail := by
  have accepted : (Header.mk name [.scalar .uint] [.scalar kind] true).accepts [x] = true :=
    show (Atom.uint.accepts x && true) = true by simp [word]
  by_cases h : x < n
  · simp [Endpoint.admit,query,accepted,applyArgs,Field.decode,Atom.decode,
      require,h,valid h,Bind.bind,Pure.pure,Flow.bind]
  simp [Endpoint.admit,query,accepted,applyArgs,Field.decode,Atom.decode,
    require,h,Bind.bind,Pure.pure,Flow.bind]

theorem agrees {ctx : Context} (mem : row ∈ layout) (rep : Represents layout a s) :
    wanted row s (arg i) (Agrees row.endpoint a ctx i s) := by
  have ok := rep row mem
  obtain ⟨name,slot,kind,_|n,get⟩ := row
  · obtain ⟨same,valid⟩ := ok 0 (show 0 < 1 by decide)
    change s.current slot = get a 0 at same
    change kind.accepts (get a 0) = true at valid
    refine Or.inr ⟨get a 0,slot,rfl,congrArg (write 32) same,rfl,?_⟩
    exact scalar_ok (name:=name) (get:=get) (ctx:=ctx) valid
  · have word : arg i < 2^256 := read_lt 32 (i.data.drop 4)
    have h := array_ok (name:=name) (a:=a) (get:=get) (n:=n) (kind:=kind) (ctx:=ctx)
      (x:=arg i) (show decide (arg i < 2^256) = true from decide_eq_true word) (fun small => (ok _ small).2)
    change if arg i < n then fetch s _ (slot+arg i) else _
    split
    next small =>
      rw [ite_eq_left small] at h
      exact Or.inr ⟨get a (arg i),slot+arg i,rfl,congrArg (write 32) (ok _ small).1,rfl,h⟩
    next big =>
      rw [ite_eq_right big] at h
      exact Or.inl ⟨rfl,rfl,rfl,h⟩

def Implements (r : FieldRead σ) (t : Trace) :=
  ∀ (data : Nat → Nat) i e s Q, wanted r s (data 4) Q → t.eval data i e s Q [] s

variable {x : Nat}

/-- Normal forms of a bounds check. The same proof works for every array
length, including the empty range and for arbitrary calldata suffixes. -/

theorem bounded {n base : Nat} {Q : Post}
    (h : if x < n then fetch s Q (base+x) else Q true [] s) :
    (flag (flag (x < n) = 0) = 0 → fetch s Q (base+x)) ∧
    (flag (flag (x < n) = 0) ≠ 0 → Q true [] s) := by
  split at h <;> simp_all [flag]

theorem shifted {n base : Nat} {Q : Post} (limit : base+n ≤ modulus)
    (h : if x < n then fetch s Q (base+x) else Q true [] s) :
    (flag (flag (x < n) = 0) = 0 → fetch s Q ((base+x)%modulus)) ∧
    (flag (flag (x < n) = 0) ≠ 0 → Q true [] s) := by
  obtain ⟨ok,bad⟩ := bounded h
  refine ⟨fun live => ?_,bad⟩
  have small : x < n := by
    by_cases h : x < n
    · exact h
    simp [flag,h] at live
  rw [Nat.mod_eq_of_lt (by omega)]
  exact ok live

end FormalEVM.IR.Auto.Surface
