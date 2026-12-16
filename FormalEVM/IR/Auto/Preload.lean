import FormalEVM.IR.Auto.Compact

namespace FormalEVM.IR.Auto
open EVM Region StaticABI

namespace Preload

/-- A common ABI word with an optional literal below it. Its use in each
    handler is proved directly from the stack at the selected entry. -/
structure Prefix where
  offset : Nat
  literal : Option Nat

namespace Prefix

def size (p : Prefix) := if p.literal.isSome then 5 else 3

def fee (p : Prefix) := if p.literal.isSome then 9 else 6

def words (p : Prefix) (i : Input) :=
  read 32 (i.data.drop p.offset) :: p.literal.toList

theorem room (p : Prefix) (i : Input) : (p.words i).length ≤ 2 := by
  cases p with | mk n k => cases k <;> simp [words]

def check (p : Prefix) (c : Bytes) (pc : Nat) :=
  match p.literal with
  | none => sees c pc [.lit 1 p.offset,.op 0x35]
  | some n => sees c pc [.lit 1 n,.lit 1 p.offset,.op 0x35]

theorem load {p : Prefix} {i : Input} {c : Bytes} {pc : Nat} (h : p.check c pc = true) :
    Path c i ⟨pc,[],[]⟩ p.fee ⟨pc+p.size,p.words i,[]⟩ := by
  rcases p with ⟨off,_|k⟩ <;>
    simp only [check,sees,Bool.and_eq_true,decide_eq_true_eq] at h
  · obtain ⟨⟨a,v⟩,b,_⟩ := h
    refine Path.first (Proof.Steps.push1 a v) (by simp [fee]) ?_
    refine Path.first (g := 3) ?_ (by simp [words,fee]) (.refl _)
    simp only [step,b]; rfl
  obtain ⟨⟨a,v⟩,⟨b,w⟩,d,_⟩ := h
  refine Path.first (Proof.Steps.push1 a v) (by simp [fee]) ?_
  refine Path.first (Proof.Steps.push1 b w) (by simp [fee]) ?_
  refine Path.first (g := 3) ?_ (by simp [words,fee]) (.refl _)
  simp only [step,d]; rfl

/-- An explicit rejection branch is useful when short or paid calls are
    frequent. It runs before both the cache and the selector are read. -/
def head (p : Prefix) (c : Bytes) (n bad : Nat) (r : Compact.Rule) (early : Bool) :=
  if early then
    (sees c 0 [.lit 1 n,.op 0x36,.op 0x10] && Compact.tailCheck c 4 bad true) &&
    p.check c 9 && sees c (9+p.size) [.op 0x5f,.op 0x35,.lit 1 224,.op 0x1c]
  else p.check c 0 && Compact.uniformAt c p.size n r

def site (p : Prefix) (r : Compact.Rule) (early : Bool) :=
  if early then 9+p.size+5 else p.size+11+r.width

def cost (p : Prefix) (r : Compact.Rule) (early : Bool) :=
  if early then 26+p.fee+11 else p.fee+(24+r.cost)

private theorem select {pc : Nat} {xs : List Nat} {i : Input} {c : Bytes}
    (h : sees c pc [.op 0x5f,.op 0x35,.lit 1 224,.op 0x1c] = true)
    (room : xs.length ≤ 2) :
    Path c i ⟨pc,xs,[]⟩ 11 ⟨pc+5,sig i::xs,[]⟩ := by
  simp only [sees,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨a,b,⟨d,v⟩,f,_⟩ := h
  refine Path.first (g := 2) (b := ⟨pc+1,0::xs,[]⟩) ?_ (by simp; omega) ?_
  · simp only [step,a]
  refine Path.first (g := 3) (b := ⟨pc+2,read 32 i.data::xs,[]⟩) ?_ (by simp; omega) ?_
  · simp only [step,b]; rfl
  refine Path.first (Proof.Steps.push1 d v) (by simp; omega) ?_
  refine Path.first (g := 3) ?_ (by simp; omega) (.refl _)
  unfold sig
  rw [← selector]
  simp only [step,f]

theorem arrive {p : Prefix} {i : Input} {c : Bytes} {r : Compact.Rule}
    {n bad : Nat} {early : Bool} (h : p.head c n bad r early = true)
    (reject : Region.reject c bad = true) :
    (¬ allowed n i ∧ Path c i {} 26 ⟨bad,[],[]⟩) ∨
    Path c i {} (p.cost r early)
      ⟨p.site r early,r.result (sig i) (Compact.guardWord n i)::p.words i,[]⟩ := by
  have room := p.room i
  cases early <;> simp only [head,site,cost,Bool.false_eq_true,↓reduceIte,
    Bool.and_eq_true] at h ⊢
  · have pre := load (i := i) h.1
    rw [Nat.zero_add] at pre
    exact .inr (pre.trans (Compact.uniformOn h.2 (by omega)))
  obtain ⟨⟨⟨a,b⟩,ld⟩,s⟩ := h
  have step := Compact.checkSizeOn (pc := 0) (i := i) (xs := [])
    (Bool.and_eq_true_iff.mpr ⟨a,b⟩) reject (by simp) (by simp)
  by_cases ok : allowed n i
  · rw [ite_eq_left ok] at step
    rw [r.pass (Compact.guard_zero.mpr ok)]
    exact .inr ((step.trans (load ld)).trans (select s room))
  rw [ite_eq_right ok] at step
  exact .inl ⟨ok,step⟩

end Prefix

variable {α : Type} (entry : α → Bucket.Method) (consume : α → Bool)
variable {i : Input} {c : Bytes} {bad pc target x tag : Nat} {xs : List Nat}

/-- Each comparison preserves the payload. Only the final comparison
    consumes the selector and falls through to the last handler. -/
def dispatch (c : Bytes) (bad : Nat) : Nat → List α → Bool
  | _, [] => false
  | site, k::ks =>
    if ks.isEmpty then consume k && Compact.fused c site bad (entry k).tag 4 (entry k).pc false true
    else !consume k && decide (0 < (entry k).pc) &&
      Region.Compact.arm c site (entry k).tag ((entry k).pc-1) false &&
      sees c ((entry k).pc-1) [.op 0x5b] &&
      dispatch c bad (site+10) ks

private theorem terminal (h : Compact.fused c pc bad tag 4 target false true = true)
    (reject : Region.reject c bad = true) (room : xs.length ≤ 2) :
    Path c i ⟨pc,x::xs,[]⟩ 19 ⟨if x = tag then target else bad,xs,[]⟩ := by
  simp only [Compact.fused,↓reduceIte,sees,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨a,v⟩,b,_⟩,⟨_,rfl⟩,j⟩ := h
  refine Path.first (Proof.Steps.push4 a v) (by simp; omega) ?_
  refine Path.first (g := 3) (b := ⟨pc+6,(tag ^^^ x)::xs,[]⟩) ?_ (by simp; omega) ?_
  · simp only [step,b]
  have p := Compact.tailPath (x := tag ^^^ x) (i := i) (xs := xs) j reject (by omega)
  simp only [Proof.xor_zero,true_or,and_true,eq_comm (a := tag)] at p
  exact p

theorem route (ks : List α) (ok : dispatch entry consume c bad pc ks = true)
    (reject : Region.reject c bad = true) (room : xs.length ≤ 2) :
    ∃ g ≤ 22 * ks.length + 1,
      ((∀ j ∈ ks, x ≠ (entry j).tag) ∧ Path c i ⟨pc,x::xs,[]⟩ g ⟨bad,xs,[]⟩) ∨
      (∃ k ∈ ks, x = (entry k).tag ∧
        Path c i ⟨pc,x::xs,[]⟩ g ⟨(entry k).pc,if consume k then xs else x::xs,[]⟩) := by
  induction ks generalizing pc with
  | nil => simp [dispatch] at ok
  | cons k ks ih =>
    rw [dispatch] at ok
    rw [List.length_cons]
    by_cases last : ks = []
    · subst ks
      rw [ite_eq_left (by rfl),Bool.and_eq_true] at ok
      have ending := terminal (x := x) (i := i) ok.2 reject room
      refine ⟨19,by simp,?_⟩
      by_cases hit : x = (entry k).tag
      · rw [ite_eq_left hit] at ending
        exact .inr ⟨k,by simp,hit,by rw [ite_eq_left ok.1]; exact ending⟩
      · rw [ite_eq_right hit] at ending
        exact .inl ⟨by simpa using hit,ending⟩
    rw [ite_eq_right (by simpa using last),Bool.and_eq_true,Bool.and_eq_true,
      Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨⟨⟨keep,pos⟩,arm⟩,dest⟩,more⟩ := ok
    have branch := Compact.branchOn (x := x) (i := i) (xs := xs) (by omega) arm
    by_cases hit : x = (entry k).tag
    · rw [ite_eq_left hit] at branch
      refine ⟨22 + 1,by omega,.inr ⟨k,by simp,hit,?_⟩⟩
      rw [ite_eq_right (by simpa using keep)]
      simp only [sees,Bool.and_eq_true,decide_eq_true_eq] at dest
      refine branch.trans ?_
      refine Path.first (g := 1) ?_ (by simp; omega) (.refl _)
      simp only [step,dest.1,Nat.sub_add_cancel pos]
    rw [ite_eq_right hit] at branch
    obtain ⟨g,bound,h⟩ := ih more
    refine ⟨22+g,by omega,?_⟩
    rcases h with ⟨miss,path⟩ | ⟨j,mem,eq,path⟩
    · refine .inl ⟨?_,branch.trans path⟩
      intro j mem
      rcases List.mem_cons.mp mem with rfl|h
      · exact hit
      exact miss j h
    exact .inr ⟨j,List.mem_cons_of_mem _ mem,eq,branch.trans path⟩

end Preload

structure Preload (α : Type) (d : DSL.Contract) (c : Bytes) where
  rows : List α
  order : List α
  same : ∀ k, k ∈ order ↔ k ∈ rows
  entry : α → Bucket.Method
  method : α → DSL.Method
  fail : Nat
  consume : α → Bool
  floor : Nat
  cache : Preload.Prefix
  rule : Compact.Rule := .zero
  early : Bool := false
  header : (cache.head c floor fail rule early &&
    order.all (fun k => rule.accepts (entry k).tag && decide (size (method k) = floor))) = true
  checked : Preload.dispatch entry consume c fail (cache.site rule early) order = true
  bounded : cache.cost rule early + (22 * order.length + 1) ≤ 235
  reject : Region.reject c fail = true
  unique : ∀ k j, (entry k).tag = (entry j).tag → k = j
  selectors : ∀ k, methodID (method k).toSignature.canonical = (entry k).tag
  valid : d.valid = true
  methods : d.methods = rows.map method
  names : ∀ k, d.method (method k).name = some (method k)

def Preload.Handler (d : DSL.Contract) (c : Bytes) (l : Layout) (m : DSL.Method)
    (pc : Nat) (cache : Preload.Prefix) (consume : Bool) :=
  ∀ (i : Input) (e : Storage.Env) (s : Storage.State), e.Valid → Good d l s →
    Decodes m i → Reached c i e s 235
      ⟨pc,if consume then cache.words i else sig i :: cache.words i,[]⟩ s →
    ∃ t r, Refines d l c m i e s t r

theorem Preload.routePost {α d c l} (post : Postcondition) (r : Preload α d c)
    (handlers : ∀ k, Handles d c l post (r.method k) (r.entry k).pc
      (fun i => if r.consume k then r.cache.words i else sig i :: r.cache.words i))
    (types : ∀ k, ∀ ty ∈ (r.method k).inputs, ty = .uint) :
    Auto.Routed d l c post := by
  intro i e s env good
  have h := r.header
  simp only [Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at h
  obtain ⟨head,uniform⟩ := h
  have room := r.cache.room i
  rcases Prefix.arrive (i := i) head r.reject with ⟨no,deny⟩ | pre
  · have q := Reached.start (e := e) (s := s) (Storage.Path.ofPure deny) (by decide : 26 ≤ 235)
    refine .inl ⟨?_,q.abort r.reject (by simp) (by decide)⟩
    intro m member dec
    rw [r.methods] at member
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp member
    exact no (by rw [← (uniform k ((r.same k).mpr hk)).2]; exact dec.2.1)
  obtain ⟨cost,cap,next⟩ := route (x := r.rule.result (sig i) (Compact.guardWord r.floor i)) (i := i)
    r.entry r.consume r.order r.checked r.reject room
  have bound : r.cache.cost r.rule r.early + cost ≤ 235 := by have := r.bounded; omega
  rcases next with ⟨miss,path⟩ | ⟨k,mem,eq,path⟩
  · have q := Reached.start (e := e) (s := s) (Storage.Path.ofPure (pre.trans path)) bound
    refine .inl ⟨?_,q.abort r.reject (by omega) (by decide)⟩
    intro m member dec
    rw [r.methods] at member
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp member
    have mem := (r.same k).mpr hk
    have gate := dec.2.1
    rw [(uniform k mem).2] at gate
    apply miss k mem
    exact (r.rule.pass (i := i) (Compact.guard_zero.mpr gate)).trans (dec.1.trans (r.selectors k))
  obtain ⟨nz,wide⟩ := uniform k mem
  have gate : allowed r.floor i := by
    by_cases no : allowed r.floor i
    · exact no
    exact (Compact.Rule.miss (i := i) (mt Compact.guard_zero.mp no) nz eq.symm).elim
  have q := Reached.start (e := e) (s := s) (Storage.Path.ofPure (pre.trans path)) bound
  rw [r.rule.pass (Compact.guard_zero.mpr gate)] at eq q
  have only : ∀ m ∈ d.methods, Decodes m i → r.method k = m := by
    intro m member dec
    rw [r.methods] at member
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp member
    rw [r.unique k j (eq.symm.trans (dec.1.trans (r.selectors j)))]
  have dec : Decodes (r.method k) i :=
    ⟨eq.trans (r.selectors k).symm,by rw [wide]; exact gate,uintOnly _ (types k) i⟩
  have h := handlers k i e s env good dec q
  refine .inr ⟨r.method k,?_,dec,only,h⟩
  rw [r.methods]
  exact List.mem_map_of_mem ((r.same k).mp mem)

theorem Preload.runtime {α d c l} (r : Preload α d c)
    (handlers : ∀ k, Handler d c l (r.method k) (r.entry k).pc r.cache (r.consume k))
    (types : ∀ k, ∀ ty ∈ (r.method k).inputs, ty = .uint) :
    Runtime d l c := by
  refine r.routePost (Named d l c) ?_ types
  intro k
  exact Handles.named r.valid (r.names k) (handlers k)

end FormalEVM.IR.Auto
