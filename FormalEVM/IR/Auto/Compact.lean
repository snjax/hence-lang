import FormalEVM.IR.Auto.Steps
import FormalEVM.IR.CompactDispatch

namespace FormalEVM.IR.Auto
open EVM Region StaticABI

namespace Compact
variable {c : Bytes} {i : Input} {pc x tag dest : Nat}

/-- The selector remains on the stack through the terminal so the handler
    can return or revert without emitting a POP. -/
def Handler (d : DSL.Contract) (c : Bytes) (l : Layout) (m : DSL.Method) (pc : Nat) :=
  ∀ (i : Input) (e : Storage.Env) (s : Storage.State), e.Valid → Good d l s →
    StaticABI.Decodes m i → Reached c i e s 235 ⟨pc,[sig i],[]⟩ s →
    ∃ t r, Refines d l c m i e s t r

def body (pc n : Nat) := if n = 4 then pc else pc+7

def gate (c : Bytes) (m : Bucket.Method) (n bad : Nat) :=
  decide (m.tag % 256 ≠ 0) &&
    if n = 4 then true else sees c m.pc [.lit 1 n,.op 0x36,.op 0x10,.lit 1 bad,.op 0x57]

private theorem guarded {n bad : Nat} {m : Bucket.Method}
    (ok : gate c m n bad = true) (reject : Region.reject c bad = true)
    (hit : sig i = m.tag) (free : i.value = 0) :
    ∃ g ≤ 21, Path c i ⟨m.pc,[sig i],[]⟩ g
      ⟨if allowed n i then body m.pc n else bad,[sig i],[]⟩ := by
  obtain ⟨nz,h⟩ := Bool.and_eq_true_iff.mp ok
  by_cases z : n = 4
  · have full := Region.Compact.fullSelector (i := i) (by rw [hit]; exact of_decide_eq_true nz)
    refine ⟨0,by decide,?_⟩
    simp only [body,z,allowed,free,full,true_and,↓reduceIte]
    exact .refl _
  simp only [z,↓reduceIte,sees,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨a,v⟩,b,d,⟨f,u⟩,j,_⟩ := h
  have valid := of_decide_eq_true (Bool.and_eq_true_iff.mp reject).2
  refine ⟨21,by decide,?_⟩
  refine Path.first (Proof.Steps.push1 a v) (by simp) ?_
  refine Path.first (g := 2) (b := ⟨m.pc+3,[i.data.length,n,sig i],[]⟩) ?_ (by simp) ?_
  · simp only [step,b]
  refine Path.first (g := 3) (b := ⟨m.pc+4,[flag (i.data.length < n),sig i],[]⟩) ?_ (by simp) ?_
  · simp only [step,d]
  refine Path.first (Proof.Steps.push1 f u) (by simp) ?_
  refine Path.first (Proof.Steps.conditional j valid) (by simp) ?_
  have accept : flag (i.data.length < n) = 0 ↔ allowed n i := by simp [allowed,free,flag]
  simp only [accept,body,z,↓reduceIte]
  exact .refl _

private theorem branch (h : Region.Compact.arm c pc tag dest false = true) :
    Path c i ⟨pc,[x],[]⟩ 22 ⟨if x = tag then dest else pc+10,[x],[]⟩ := by
  simp only [Region.Compact.arm,sees,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨a,⟨b,v⟩,d,⟨f,u⟩,j,_⟩,ok⟩ := h
  refine Path.first (g := 3) (b := ⟨pc+1,[x,x],[]⟩) ?_ (by simp) ?_
  · simp only [step,a]; rfl
  refine Path.first (Proof.Steps.push4 b v) (by simp) ?_
  refine Path.first (g := 3) (b := ⟨pc+7,[flag (tag = x),x],[]⟩) ?_ (by simp) ?_
  · simp only [step,d]; rfl
  refine Path.first (Proof.Steps.push1 f u) (by simp) ?_
  refine Path.first (Proof.Steps.conditional j ok) (by simp) ?_
  by_cases eq : x = tag
  · simp only [eq,flag,↓reduceIte,Nat.one_ne_zero]
    exact .refl _
  · simp only [eq,Ne.symm eq,flag,↓reduceIte]
    exact .refl _

variable {α : Type} (tag target : α → Nat)

/-- Every comparison uses a one-byte destination. The last branch checks
    equality with XOR, jumps to the rollback arm on mismatch and falls
    through to its own handler on equality. -/
def dispatch (c : Bytes) (bad : Nat) : Nat → List α → Bool
  | _, [] => false
  | p, k::ks =>
    if ks.isEmpty then Region.Compact.finish tag target c p bad k
    else decide (0 < target k) && Region.Compact.arm c p (tag k) (target k-1) false &&
      dispatch c bad (p+10) ks

theorem route (ks : List α) (h : dispatch tag target c dest pc ks = true) :
    ∃ fee ≤ 22*ks.length+1, Path c i ⟨pc,[x],[]⟩ fee
      ⟨((lookup tag x ks).map target).getD dest,[x],[]⟩ := by
  induction ks generalizing pc with
  | nil => simp [dispatch] at h
  | cons k ks ih =>
    by_cases last : ks = []
    · subst ks
      have p := Region.Compact.terminal (i := i) (x := x) tag target
        (m := k) (c := c) (pc := pc) (dest := dest) h
      refine ⟨22,by simp,?_⟩
      by_cases eq : x = tag k <;> simpa [lookup,eq] using p
    rw [dispatch,ite_eq_right (by simpa using last)] at h
    obtain ⟨a,more⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨pos,arm⟩ := Bool.and_eq_true_iff.mp a
    have p := branch (i := i) (x := x) arm
    by_cases eq : x = tag k
    · rw [ite_eq_left eq] at p
      have land := Region.Compact.atJumpdest (x := x) (i := i)
        (of_decide_eq_true (Bool.and_eq_true_iff.mp arm).2)
      rw [Nat.sub_add_cancel (of_decide_eq_true pos : 0 < target k)] at land
      exact ⟨22+1,by rw [List.length_cons]; omega,by simpa [lookup,eq] using p.trans land⟩
    · rw [ite_eq_right eq] at p
      obtain ⟨fee,cap,tail⟩ := ih more
      exact ⟨22+fee,by rw [List.length_cons]; omega,by simpa [lookup,eq] using p.trans tail⟩

end Compact

/-- ABI rows retain their source order. A separately checked order
    admits dispatch optimized for common calls without changing the DSL. -/
structure Compact (α : Type) (d : DSL.Contract) (c : Bytes) where
  rows : List α
  order : List α
  same : ∀ k, k ∈ order ↔ k ∈ rows
  entry : α → Bucket.Method
  method : α → DSL.Method
  fail : Nat
  header : Region.Compact.entry c fail = true
  checked : Compact.dispatch (fun k => (entry k).tag) (fun k => (entry k).pc) c fail 9 order = true
  bounded : order.length ≤ 8
  reject : Region.reject c fail = true
  gates : ∀ k, Compact.gate c (entry k) (size (method k)) fail = true
  unique : ∀ k j, (entry k).tag = (entry j).tag → k = j
  selectors : ∀ k, methodID (method k).toSignature.canonical = (entry k).tag
  valid : d.valid = true
  methods : d.methods = rows.map method
  names : ∀ k, d.method (method k).name = some (method k)
  uints : ∀ k ty, ty ∈ (method k).inputs → ty = .uint

theorem Compact.runtime {α d c l} (r : Compact α d c)
    (handlers : ∀ k, Compact.Handler d c l (r.method k) (Compact.body (r.entry k).pc (size (r.method k)))) :
    Runtime d l c := by
  intro i e s env good
  by_cases free : i.value = 0
  · let tag := fun k => (r.entry k).tag
    obtain ⟨cost,cap,path⟩ := Compact.route (i := i) (x := sig i) tag
      (fun k => (r.entry k).pc) r.order r.checked
    have p := (Region.Compact.entered r.header r.reject free).trans path
    have bound : 26 + cost ≤ 203 := by have := r.bounded; omega
    cases chosen : lookup tag (sig i) r.order with
    | none =>
      rw [chosen] at p
      have q := Reached.start (e := e) (s := s) (Storage.Path.ofPure p) bound
      refine .inl ⟨?_,q.abort r.reject (by simp) (by decide)⟩
      intro m mem h
      rw [r.methods] at mem
      obtain ⟨k,hk,rfl⟩ := List.mem_map.mp mem
      have eq : sig i = tag k := h.1.trans (r.selectors k)
      simp only [lookup,List.find?_eq_none] at chosen
      simpa [eq] using chosen k ((r.same k).mpr hk)
    | some k =>
      rw [chosen] at p
      have eq : sig i = (r.entry k).tag :=
        of_decide_eq_true (List.find?_some (p := fun u => decide (sig i = tag u)) chosen)
      obtain ⟨g,lim,gate⟩ := Compact.guarded (r.gates k) r.reject eq free
      have q : Reached c i e s 235 _ s := Reached.start (Storage.Path.ofPure (p.trans gate)) (by omega)
      have only : ∀ m ∈ d.methods, Decodes m i → r.method k = m := by
        intro m mem h
        rw [r.methods] at mem
        obtain ⟨j,_,rfl⟩ := List.mem_map.mp mem
        rw [r.unique k j (eq.symm.trans (h.1.trans (r.selectors j)))]
      by_cases ok : allowed (size (r.method k)) i
      · simp only [ok,↓reduceIte] at q
        have dec : Decodes (r.method k) i :=
          ⟨eq.trans (r.selectors k).symm,ok,uintOnly _ (r.uints k) i⟩
        obtain ⟨t,result,h⟩ := handlers k i e s env good dec q
        refine .inr ⟨r.method k,?_,dec,only,h.named r.valid (r.names k) env good⟩
        rw [r.methods]
        exact List.mem_map_of_mem ((r.same k).mp (List.mem_of_find?_eq_some chosen))
      · simp only [ok,↓reduceIte] at q
        refine .inl ⟨?_,q.abort r.reject (by simp) (by decide)⟩
        intro m mem h
        cases only m mem h
        exact ok h.2.1
  · exact .inl ⟨fun _ _ h => free h.2.1.1,20,20,by decide,by decide,
      Region.Compact.nonpayable r.header r.reject free e s⟩

end FormalEVM.IR.Auto
