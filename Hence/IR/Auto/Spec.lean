import Hence.IR.StaticABI
import Hence.IR.Auto.Journal

namespace Hence.IR.Auto
open EVM

inductive Location where
  | direct (index : Nat)
  | bank (base : Nat)
  | wide (lo hi : Nat)
  /-- A physical word owned by the low field. The upper field is derived
      from the same word, so there is one write authority per pair. -/
  | low (index radix : Nat)
  | derived (read : Storage.State → Nat)

abbrev Layout := List (String × Location)

/-- Physical addresses occupied by this implementation. A derived field
is a decoder and grants no write authority. -/
def occupied (layout : Layout) : List Nat :=
  layout.flatMap fun (_,location) =>
    match location with
    | .direct k | .low k _ => [k]
    | .wide lo hi => [lo,hi]
    | .derived _ | .bank _ => []

/-- A field has a separate word for every address. The low 160 bits
are the caller or decoded address. No hash assumption is needed. -/
def banks (l : Layout) : List (String × Nat) :=
  l.filterMap fun (name,loc) =>
    match loc with
    | .bank base => some (name,base)
    | _ => none

def Allocated (l : Layout) (k : Nat) :=
  k ∈ occupied l ∨ ∃ p ∈ banks l, p.2 ≤ k ∧ k < p.2 + 2^160

def Preserves (l : Layout) (s t : Storage.State) : Prop :=
  ∀ k, ¬ Allocated l k → t.current k = s.current k

theorem Preserves.refl {l : Layout} {s : Storage.State} : Preserves l s s :=
  fun _ _ => rfl

theorem Preserves.touch {l : Layout} {s t : Storage.State} {k : Nat}
    (p : Preserves l s t) : Preserves l s (t.touch k) := p

theorem Preserves.storeAt {l : Layout} {s t : Storage.State} {k n : Nat} {e : Storage.Env}
    (inside : Allocated l k) (p : Preserves l s t) : Preserves l s (t.store e k n) := by
  intro a ha
  have ne : a ≠ k := fun eq => ha (eq.symm ▸ inside)
  simp [Storage.State.store,ne,p a ha]

theorem Preserves.store {l : Layout} {s t : Storage.State} {k n : Nat} {e : Storage.Env}
    (inside : k ∈ occupied l) (p : Preserves l s t) : Preserves l s (t.store e k n) :=
  p.storeAt (.inl inside)

def state (layout : Layout) (s : Storage.State) : DSL.State
  | .scalar field => match layout.lookup field with
    | none | some (.bank _) => 0
    | some (.direct k) => s.current k
    | some (.wide lo hi) => s.current lo + modulus * s.current hi
    | some (.low k radix) => s.current k % radix
    | some (.derived f) => f s
  | .field x owner => match (banks layout).lookup x with
    | some base => if owner < 2^160 then s.current (base + owner) else 0
    | none => 0
  | .relation .. => 0

def context (layout : Layout) (s : Storage.State) (e : Storage.Env)
    (m : DSL.Method) (i : Input) : DSL.Context :=
  {read := state layout s, sender := e.caller, static := e.static, args := StaticABI.args m i}

def Good (d : DSL.Contract) (layout : Layout) (s : Storage.State) :=
  s.Valid ∧ d.invariant (state layout s)

def response (m : DSL.Method) (n : Nat) :=
  if m.output == .unit then [] else write 32 n

def errorTag (err : DSL.ErrorDef) :=
  methodID (DSL.Signature.mk err.name err.inputs .unit .pure).canonical

def payload (err : DSL.ErrorDef) (args : List Nat) : Bytes :=
  write 4 (errorTag err) ++ args.flatMap (write 32)

def Settles (c : Bytes) (i : Input) (e : Storage.Env) (s : Storage.State)
    (m : DSL.Method) (r : DSL.Result) (t : Storage.State) (errors : List DSL.ErrorDef := [])
    (entries : List Occurrence := []) : Prop :=
  match r with
  | .failure .staticViolation =>
    e.static = true ∧ t = s ∧ ∀ gas, Storage.run c i e gas s = (.exception,s)
  | .failure .empty => t = s ∧ ∃ cap, Finished c i e s cap true [] s
  | .failure (.typed name args) =>
    t = s ∧ ∃ ty cap, (⟨name,ty⟩ : DSL.ErrorDef) ∈ errors ∧ ty.length = args.length ∧
      Finished c i e s cap true (payload ⟨name,ty⟩ args) s
  | .success n =>
    t.logs = commitLogs e.self s.logs entries ∧ (e.static = true → t.current = s.current) ∧
    ∃ cap, Finished c i e s cap false (response m n) t

def Named (d : DSL.Contract) (l : Layout) (c : Bytes) (m : DSL.Method)
    (i : Input) (e : Storage.Env) (s : Storage.State) :=
  ∃ r t trace entries, d.admits m.name (context l s e m i) [] ⟨r,trace⟩ (state l t) ∧
    Good d l t ∧ Settles c i e s m r t d.errors entries ∧ Preserves l s t ∧ Visible d r trace entries

def Runtime (d : DSL.Contract) (l : Layout) (c : Bytes) : Prop :=
  ∀ (i : Input) (e : Storage.Env) (s : Storage.State), e.Valid → Good d l s →
    ((∀ m ∈ d.methods, ¬StaticABI.Decodes m i) ∧ Finished c i e s 500 true [] s) ∨
    (∃ m ∈ d.methods, StaticABI.Decodes m i ∧
      (∀ n ∈ d.methods, StaticABI.Decodes n i → m = n) ∧ Named d l c m i e s)

def Refines (d : DSL.Contract) (l : Layout) (c : Bytes) (m : DSL.Method)
    (i : Input) (e : Storage.Env) (s t : Storage.State) (r : DSL.Result) :=
  match m.execute (context l s e m i) [] with
  | none => False
  | some p => ∃ entries, p.result = r ∧ Visible d r p.trace entries ∧ p.realizes d (state l s) (state l t) ∧
    Good d l t ∧ Settles c i e s m r t d.errors entries ∧ Preserves l s t

variable {d : DSL.Contract} {l : Layout} {c : Bytes} {i : Input} {m : DSL.Method}
  {e : Storage.Env} {s t : Storage.State} {r : DSL.Result}

theorem Refines.named (valid : d.valid = true) (found : d.method m.name = some m)
    (env : e.Valid) (good : Good d l s) (ok : Refines d l c m i e s t r) : Named d l c m i e s := by
  unfold Refines at ok
  split at ok
  · contradiction
  next p h =>
    obtain ⟨entries,a,b,x,y,z,fr⟩ := ok
    refine ⟨r,t,p.trace,entries,?_,y,z,fr,b⟩
    unfold DSL.Contract.admits
    rw [found]
    refine ⟨valid,decide_eq_true env.1,good.2,p,h,?_,x⟩
    rw [← a]

structure Table (α : Type) (d : DSL.Contract) (c : Bytes) extends StaticABI.Table α c where
  valid : d.valid = true
  methods : d.methods = rows.map method
  names : ∀ k, d.method (method k).name = some (method k)

variable {α : Type} (table : Table α d c)

def Handler (d : DSL.Contract) (c : Bytes) (l : Layout) (m : DSL.Method) (pc : Nat) :=
  ∀ (i : Input) (e : Storage.Env) (s : Storage.State), e.Valid → Good d l s →
    StaticABI.Decodes m i →
    Reached c i e s 235 ⟨pc,[],[]⟩ s →
    ∃ t r, Refines d l c m i e s t r

abbrev Arm (l : Layout) (k : α) := Handler d c l (table.method k) (table.pc k)

/-- Rejection of a dirty argument word occurs after routing but before any
    write, event or user-defined guard, even for an unused parameter. -/
def RejectsDirty (c : Bytes) (m : DSL.Method) (pc : Nat) (keep : Bool) :=
  ∀ (i : Input) (e : Storage.Env) (s : Storage.State),
    m.toSignature.accepts (StaticABI.args m i) ≠ true →
    Reached c i e s 235 ⟨pc,if keep then [Region.sig i] else [],[]⟩ s →
    Finished c i e s 500 true [] s

theorem Table.runtime (bodies : ∀ k, Arm table l k)
    (types : ∀ k, RejectsDirty c (table.method k) (table.pc k) false) :
    Runtime d l c := by
  intro i e s env ok
  by_cases has : ∃ m ∈ d.methods, StaticABI.Decodes m i
  · obtain ⟨m,mem,h⟩ := has
    rw [table.methods] at mem
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp mem
    obtain ⟨t,r,yes⟩ := bodies k i e s env ok h (table.start h e s)
    refine .inr ⟨table.method k, ?_,h,?_, yes.named table.valid (table.names k) env ok⟩
    · rw [table.methods]
      exact List.mem_map_of_mem (table.complete k)
    · intro n member a
      rw [table.methods] at member
      obtain ⟨u,_,rfl⟩ := List.mem_map.mp member
      rw [table.unique h a]
  · have bad : ∀ m ∈ d.methods, ¬StaticABI.Decodes m i :=
      fun m mem h => has ⟨m,mem,h⟩
    left
    refine ⟨bad, table.malformedBounded (by decide) ?_ e s (fun k => types k i e s)⟩
    intro k
    apply bad
    rw [table.methods]
    exact List.mem_map_of_mem (table.complete k)

end Hence.IR.Auto
