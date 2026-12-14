import FormalEVM.IR.Auto.Mask
import FormalEVM.IR.Auto.StaticFailure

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

variable {α : Type} (entry : α → Bucket.Method) (width : α → Nat) (consume : α → Bool)

/-- Only the last comparison can consume the selector. Its entry points
    directly at the body, since the length check is part of the branch. -/
def dispatch (c : Bytes) (bad : Nat) : Nat → List α → Bool
  | _, [] => false
  | p, k::ks =>
    if consume k then
      ks.isEmpty && fused c p bad (entry k).tag (width k) (entry k).pc
    else if ks.isEmpty then
      Region.Compact.finish (fun j => (entry j).tag) (fun j => (entry j).pc) c p bad k
    else decide (0 < (entry k).pc) && Region.Compact.arm c p (entry k).tag ((entry k).pc-1) false &&
      dispatch c bad (p+10) ks

def landing (i : Input) (bad : Nat) (xs : List Nat) : Option α → Frame
  | none => ⟨bad,xs,[]⟩
  | some k =>
    let pc := if consume k then (entry k).pc else body (entry k).pc (width k)
    ⟨if allowed (width k) i then pc else bad,if consume k then [] else [sig i],[]⟩

private theorem hitEnd {k : α} {ks : List α} (hit : sig i = (entry k).tag) :
    lookup (fun k => (entry k).tag) (sig i) (k::ks) = some k := by
  simp [lookup,hit]

private theorem skipEnd {k : α} {ks : List α} (hit : sig i ≠ (entry k).tag) :
    lookup (fun k => (entry k).tag) (sig i) (k::ks) =
    lookup (fun k => (entry k).tag) (sig i) ks := by
  simp [lookup,hit]

def Routed (c : Bytes) (i : Input) (pc dest : Nat) (ks : List α) : Prop :=
    ∃ fee ≤ 22*ks.length+22, ∃ xs : List Nat, xs.length ≤ 1 ∧
      Path c i ⟨pc,[sig i],[]⟩ fee
        (landing entry width consume i dest xs (lookup (fun k => (entry k).tag) (sig i) ks))

private theorem lastFused {k : α} (drop : consume k = true)
    (h : fused c pc dest (entry k).tag (width k) (entry k).pc = true)
    (reject : Region.reject c dest = true) (free : i.value = 0) :
    Routed entry width consume c i pc dest [k] := by
  have p := fusedPath h reject free
  refine ⟨if width k = 4 then 19 else 30,?_,[],by simp,?_⟩
  · split <;> simp
  by_cases hit : sig i = (entry k).tag
  · rw [hitEnd entry hit]
    simp only [hit, true_and, landing, drop, ↓reduceIte] at p ⊢
    exact p
  · rw [skipEnd entry hit]
    rw [ite_eq_right (fun a : sig i = (entry k).tag ∧ allowed (width k) i => hit a.1)] at p
    exact p

private theorem lastCompact {k : α} (drop : ¬ consume k = true)
    (gateOk : gate c (entry k) (width k) dest = true)
    (h : Region.Compact.finish (fun j => (entry j).tag) (fun j => (entry j).pc) c pc dest k = true)
    (reject : Region.reject c dest = true) (free : i.value = 0) :
    Routed entry width consume c i pc dest [k] := by
  have p := Region.Compact.terminal (i := i) (x := sig i) (fun j => (entry j).tag)
    (fun j => (entry j).pc) (m := k) (c := c) (pc := pc) (dest := dest) h
  by_cases hit : sig i = (entry k).tag
  · rw [ite_eq_left hit] at p
    obtain ⟨g,cap,q⟩ := guarded gateOk reject hit free
    refine ⟨22+g,by simp; omega,[sig i],by simp,?_⟩
    rw [hitEnd entry hit]
    simp only [landing,drop]
    exact p.trans q
  · rw [ite_eq_right hit] at p
    refine ⟨22,by simp,[sig i],by simp,?_⟩
    rw [skipEnd entry hit]
    exact p

private theorem viaBranch {k : α} {ks : List α} (drop : ¬ consume k = true)
    (gateOk : gate c (entry k) (width k) dest = true)
    (pos : 0 < (entry k).pc)
    (arm : Region.Compact.arm c pc (entry k).tag ((entry k).pc-1) false = true)
    (rest : Routed entry width consume c i (pc+10) dest ks)
    (reject : Region.reject c dest = true) (free : i.value = 0) :
    Routed entry width consume c i pc dest (k::ks) := by
  have p := branch (i := i) (x := sig i) arm
  by_cases hit : sig i = (entry k).tag
  · rw [ite_eq_left hit] at p
    have land := Region.Compact.atJumpdest (x := sig i) (i := i)
      (of_decide_eq_true (Bool.and_eq_true_iff.mp arm).2)
    rw [Nat.sub_add_cancel pos] at land
    obtain ⟨g,cap,q⟩ := guarded gateOk reject hit free
    refine ⟨22+1+g,by rw [List.length_cons]; omega,[sig i],by simp,?_⟩
    rw [hitEnd entry hit]
    simp only [landing,drop]
    exact (p.trans land).trans q
  · rw [ite_eq_right hit] at p
    obtain ⟨fee,cap,xs,len,tail⟩ := rest
    refine ⟨22+fee,by rw [List.length_cons]; omega,xs,len,?_⟩
    rw [skipEnd entry hit]
    exact p.trans tail

theorem route (ks : List α) (h : dispatch entry width consume c dest pc ks = true)
    (gates : ∀ k, (consume k || gate c (entry k) (width k) dest) = true)
    (reject : Region.reject c dest = true) (free : i.value = 0) :
    Routed entry width consume c i pc dest ks := by
  induction ks generalizing pc with
  | nil => simp [dispatch] at h
  | cons k ks ih =>
    rw [dispatch] at h
    by_cases drop : consume k = true
    · rw [ite_eq_left drop,Bool.and_eq_true] at h
      obtain ⟨last,op⟩ := h
      have nil : ks = [] := by simpa using last
      subst ks
      exact lastFused entry width consume drop op reject free
    rw [ite_eq_right drop] at h
    have gateOk : gate c (entry k) (width k) dest = true := by simpa [drop] using gates k
    by_cases last : ks = []
    · subst ks
      exact lastCompact entry width consume drop gateOk h reject free
    rw [ite_eq_right (by simpa using last)] at h
    obtain ⟨a,more⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨pos,arm⟩ := Bool.and_eq_true_iff.mp a
    exact viaBranch entry width consume drop gateOk (of_decide_eq_true pos) arm (ih more) reject free

/-- Selector zero cannot reach a handler on a masked entry. This includes
    both possible lengths of the last comparison and all calldata sizes. -/
theorem missZero (ks : List α)
    (h : dispatch entry width consume c dest pc ks = true)
    (nonzero : ∀ k ∈ ks, (entry k).tag ≠ 0)
    (reject : Region.reject c dest = true) :
    ∃ fee ≤ 22*ks.length+8, ∃ xs : List Nat, xs.length ≤ 1 ∧
      Path c i ⟨pc,[0],[]⟩ fee ⟨dest,xs,[]⟩ := by
  induction ks generalizing pc with
  | nil => simp [dispatch] at h
  | cons k ks ih =>
    have skip := Ne.symm (nonzero k (by simp))
    rw [dispatch] at h
    by_cases drop : consume k = true
    · rw [ite_eq_left drop,Bool.and_eq_true] at h
      obtain ⟨last,op⟩ := h
      have nil : ks = [] := by simpa using last
      subst ks
      have p := fusedWith (x := 0) (i := i) op reject
      simp only [skip,false_and,↓reduceIte] at p
      exact ⟨_,by split <;> simp,[],by simp,p⟩
    rw [ite_eq_right drop] at h
    by_cases last : ks = []
    · subst ks
      rw [ite_eq_left (by rfl)] at h
      have p := Region.Compact.terminal (i := i) (x := 0) (fun j => (entry j).tag)
        (fun j => (entry j).pc) (m := k) (c := c) (pc := pc) (dest := dest) h
      rw [ite_eq_right skip] at p
      exact ⟨22,by simp,[0],by simp,p⟩
    rw [ite_eq_right (by simpa using last)] at h
    obtain ⟨a,more⟩ := Bool.and_eq_true_iff.mp h
    have p := branch (i := i) (x := 0) (Bool.and_eq_true_iff.mp a).2
    rw [ite_eq_right skip] at p
    obtain ⟨fee,cap,xs,len,tail⟩ := ih more (fun j hj => nonzero j (List.mem_cons_of_mem _ hj))
    exact ⟨22+fee,by rw [List.length_cons]; omega,xs,len,p.trans tail⟩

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
  mask : Bool := false
  header : (if mask then Compact.maskEntry c && order.all (fun k => decide ((entry k).tag ≠ 0))
            else Region.Compact.entry c fail) = true
  consume : α → Bool := fun _ => false
  checked : Compact.dispatch entry (fun k => size (method k)) consume c fail (if mask then 8 else 9) order = true
  bounded : order.length ≤ 8
  reject : Region.reject c fail = true
  gates : ∀ k, (consume k || Compact.gate c (entry k) (size (method k)) fail) = true
  unique : ∀ k j, (entry k).tag = (entry j).tag → k = j
  selectors : ∀ k, methodID (method k).toSignature.canonical = (entry k).tag
  valid : d.valid = true
  methods : d.methods = rows.map method
  names : ∀ k, d.method (method k).name = some (method k)
  uints : ∀ k ty, ty ∈ (method k).inputs → ty = .uint

private theorem Compact.start {α d c} (r : Compact α d c) {i : Input} (free : i.value = 0) :
    ∃ g ≤ 26, Path c i {} g ⟨if r.mask then 8 else 9,[sig i],[]⟩ := by
  have h := r.header
  cases mode : r.mask <;> simp only [mode,Bool.false_eq_true,↓reduceIte] at h ⊢
  · exact ⟨26,by decide,Region.Compact.entered h r.reject free⟩
  · have p := Compact.masked (i := i) (Bool.and_eq_true_iff.mp h).1
    rw [ite_eq_left free] at p
    exact ⟨21,by decide,p⟩

private theorem Compact.denyPaid {α d c} (r : Compact α d c) {i : Input} (paid : i.value ≠ 0)
    (e : Storage.Env) (s : Storage.State) : Finished c i e s 300 true [] s := by
  have h := r.header
  have ok := r.checked
  cases mode : r.mask <;> simp only [mode,Bool.false_eq_true,↓reduceIte] at h ok
  · exact ⟨20,20,by decide,by decide,Region.Compact.nonpayable h r.reject paid e s⟩
  obtain ⟨head,nonzero⟩ := Bool.and_eq_true_iff.mp h
  simp only [List.all_eq_true,decide_eq_true_eq] at nonzero
  have p := Compact.masked (i := i) head
  rw [ite_eq_right paid] at p
  obtain ⟨cost,cap,xs,len,path⟩ := Compact.missZero (i := i) r.entry
    (fun k => size (r.method k)) r.consume r.order ok nonzero r.reject
  have bound : 21 + cost ≤ 235 := by have := r.bounded; omega
  have q := Reached.start (e := e) (s := s) (Storage.Path.ofPure (p.trans path)) bound
  exact q.abort r.reject (by omega) (by decide)

theorem Compact.runtime {α d c l} (r : Compact α d c)
    (handlers : ∀ k, if r.consume k then Auto.Handler d c l (r.method k) (r.entry k).pc
      else Compact.Handler d c l (r.method k) (Compact.body (r.entry k).pc (size (r.method k)))) :
    Runtime d l c := by
  intro i e s env good
  by_cases free : i.value = 0
  · let tag := fun k => (r.entry k).tag
    obtain ⟨cost,cap,xs,len,path⟩ := Compact.route r.entry (fun k => size (r.method k))
      r.consume r.order r.checked r.gates r.reject free
    obtain ⟨base,limit,pre⟩ := r.start free
    have p := pre.trans path
    have bound : base + cost ≤ 235 := by have := r.bounded; omega
    cases chosen : lookup tag (sig i) r.order with
    | none =>
      rw [chosen] at p
      simp only [Compact.landing] at p
      have q := Reached.start (e := e) (s := s) (Storage.Path.ofPure p) bound
      refine .inl ⟨?_,q.abort r.reject (by omega) (by decide)⟩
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
      simp only [Compact.landing] at p
      have q : Reached c i e s 235 _ s := Reached.start (Storage.Path.ofPure p) bound
      have only : ∀ m ∈ d.methods, Decodes m i → r.method k = m := by
        intro m mem h
        rw [r.methods] at mem
        obtain ⟨j,_,rfl⟩ := List.mem_map.mp mem
        rw [r.unique k j (eq.symm.trans (h.1.trans (r.selectors j)))]
      by_cases ok : allowed (size (r.method k)) i
      · simp only [ok,↓reduceIte] at q
        have dec : Decodes (r.method k) i :=
          ⟨eq.trans (r.selectors k).symm,ok,uintOnly _ (r.uints k) i⟩
        have run : ∃ t result, Refines d l c (r.method k) i e s t result := by
          have handle := handlers k
          split at handle <;> rename_i consumed <;> simp only [consumed,↓reduceIte] at q <;>
            exact handle i e s env good dec q
        obtain ⟨t,result,h⟩ := run
        refine .inr ⟨r.method k,?_,dec,only,h.named r.valid (r.names k) env good⟩
        rw [r.methods]
        exact List.mem_map_of_mem ((r.same k).mp (List.mem_of_find?_eq_some chosen))
      · simp only [ok,↓reduceIte] at q
        refine .inl ⟨?_,q.abort r.reject (by split <;> simp) (by decide)⟩
        intro m mem h
        cases only m mem h
        exact ok h.2.1
  · exact .inl ⟨fun _ _ h => free h.2.1.1,r.denyPaid free e s⟩

end FormalEVM.IR.Auto
