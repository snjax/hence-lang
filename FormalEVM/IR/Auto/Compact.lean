import FormalEVM.IR.Auto.Routing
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

def body (pc n : Nat) (pay : Bool := false) :=
  if n = 4 then pc else afterTail (pc+4) pay

def gate (c : Bytes) (m : Bucket.Method) (n bad : Nat) (pay : Bool := false) :=
  decide (m.tag % 256 ≠ 0) &&
    if n = 4 then !pay
    else sees c m.pc [.lit 1 n,.op 0x36,.op 0x10] && tailCheck c (m.pc+4) bad pay

theorem checkSizeOn {xs : List Nat} {n bad : Nat} {pay : Bool}
    (h : (sees c pc [.lit 1 n,.op 0x36,.op 0x10] && tailCheck c (pc+4) bad pay) = true)
    (reject : Region.reject c bad = true) (free : pay = false → i.value = 0)
    (room : xs.length ≤ 1022) :
    Path c i ⟨pc,xs,[]⟩ (8+tailFee pay)
      ⟨if allowed n i then afterTail (pc+4) pay else bad,xs,[]⟩ := by
  simp only [sees,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨a,v⟩,b,d,_⟩,check⟩ := h
  have p : Path c i ⟨pc,xs,[]⟩ 8
      ⟨pc+4,(flag (i.data.length < n))::xs,[]⟩ := by
    refine Path.first (Proof.Steps.push1 a v) (by simp; omega) ?_
    refine Path.first (g := 2) (b := ⟨pc+3,i.data.length::n::xs,[]⟩) ?_ (by simp; omega) ?_
    · simp only [step,b]
    refine Path.first (g := 3) (b := ⟨pc+4,(flag (i.data.length < n))::xs,[]⟩) ?_ (by simp; omega) (.refl _)
    simp only [step,d]
  have accept : flag (i.data.length < n) = 0 ∧ (pay = false ∨ i.value = 0) ↔ allowed n i := by
    rw [Proof.flag_zero,Nat.not_lt]
    exact ⟨fun h => ⟨h.2.elim free id,h.1⟩, fun h => ⟨h.2,.inr h.1⟩⟩
  have path := p.trans (tailPath check reject room)
  simp only [accept] at path
  exact path

theorem checkSize {n bad : Nat} {pay : Bool}
    (h : (sees c pc [.lit 1 n,.op 0x36,.op 0x10] && tailCheck c (pc+4) bad pay) = true)
    (reject : Region.reject c bad = true) (free : pay = false → i.value = 0) :
    Path c i ⟨pc,[sig i],[]⟩ (8+tailFee pay)
      ⟨if allowed n i then afterTail (pc+4) pay else bad,[sig i],[]⟩ :=
  checkSizeOn h reject free (by simp)

private theorem guarded {n bad : Nat} {m : Bucket.Method} {pay : Bool}
    (ok : gate c m n bad pay = true) (reject : Region.reject c bad = true)
    (hit : sig i = m.tag) (free : pay = false → i.value = 0) :
    ∃ g ≤ 26, Path c i ⟨m.pc,[sig i],[]⟩ g
      ⟨if allowed n i then body m.pc n pay else bad,[sig i],[]⟩ := by
  obtain ⟨nz,h⟩ := Bool.and_eq_true_iff.mp ok
  by_cases z : n = 4
  · have full := Region.Compact.fullSelector (i := i) (by rw [hit]; exact of_decide_eq_true nz)
    have f := free (by simpa [z] using h)
    refine ⟨0,by decide,?_⟩
    simp only [body,z,allowed,f,full,true_and,↓reduceIte]
    exact .refl _
  simp only [z,↓reduceIte] at h
  refine ⟨8+tailFee pay,by cases pay <;> decide,?_⟩
  simp only [body,z,↓reduceIte]
  exact checkSize h reject free

theorem branchOn {xs : List Nat} (room : xs.length ≤ 1021)
    (h : Region.Compact.arm c pc tag dest false = true) :
    Path c i ⟨pc,x::xs,[]⟩ 22 ⟨if x = tag then dest else pc+10,x::xs,[]⟩ := by
  simp only [Region.Compact.arm,sees,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨a,⟨b,v⟩,d,⟨f,u⟩,j,_⟩,ok⟩ := h
  refine Path.first (g := 3) (b := ⟨pc+1,x::x::xs,[]⟩) ?_ (by simp; omega) ?_
  · simp only [step,a]; rfl
  refine Path.first (Proof.Steps.push4 b v) (by simp; omega) ?_
  refine Path.first (g := 3) (b := ⟨pc+7,flag (tag = x)::x::xs,[]⟩) ?_ (by simp; omega) ?_
  · simp only [step,d]; rfl
  refine Path.first (Proof.Steps.push1 f u) (by simp; omega) ?_
  refine Path.first (Proof.Steps.conditional j ok) (by simp; omega) ?_
  by_cases eq : x = tag
  · simp only [eq,flag,↓reduceIte,Nat.one_ne_zero]
    exact .refl _
  · simp only [eq,Ne.symm eq,flag,↓reduceIte]
    exact .refl _

theorem branch (h : Region.Compact.arm c pc tag dest false = true) :
    Path c i ⟨pc,[x],[]⟩ 22 ⟨if x = tag then dest else pc+10,[x],[]⟩ :=
  branchOn (by simp) h

variable {α : Type} (entry : α → Bucket.Method) (width : α → Nat) (consume : α → Bool)

/-- Only the last comparison can consume the selector. Its entry points
    directly at the body, since the length check is part of the branch. -/
def dispatchAt (pay : Bool) (c : Bytes) (bad : Nat) : Nat → List α → Bool
  | _, [] => false
  | p, k::ks =>
    if consume k then
      ks.isEmpty && fused c p bad (entry k).tag (width k) (entry k).pc pay
    else if ks.isEmpty then
      Region.Compact.finish (fun j => (entry j).tag) (fun j => (entry j).pc) c p bad k
    else decide (0 < (entry k).pc) && Region.Compact.arm c p (entry k).tag ((entry k).pc-1) false &&
      dispatchAt pay c bad (p+10) ks

def dispatch (c : Bytes) (bad pc : Nat) (ks : List α) :=
  dispatchAt entry width consume false c bad pc ks

variable {pay : Bool}

def landing (pay : Bool) (i : Input) (bad : Nat) (xs : List Nat) : Option α → Frame
  | none => ⟨bad,xs,[]⟩
  | some k =>
    let pc := if consume k then (entry k).pc else body (entry k).pc (width k) pay
    ⟨if allowed (width k) i then pc else bad,if consume k then [] else [sig i],[]⟩

private theorem hitEnd {k : α} {ks : List α} (hit : sig i = (entry k).tag) :
    lookup (fun k => (entry k).tag) (sig i) (k::ks) = some k := by
  simp [lookup,hit]

private theorem skipEnd {k : α} {ks : List α} (hit : sig i ≠ (entry k).tag) :
    lookup (fun k => (entry k).tag) (sig i) (k::ks) =
    lookup (fun k => (entry k).tag) (sig i) ks := by
  simp [lookup,hit]

def Routed (pay : Bool) (c : Bytes) (i : Input) (pc dest : Nat) (ks : List α) : Prop :=
    ∃ fee ≤ 22*ks.length+27, ∃ xs : List Nat, xs.length ≤ 1 ∧
      Path c i ⟨pc,[sig i],[]⟩ fee
        (landing entry width consume pay i dest xs (lookup (fun k => (entry k).tag) (sig i) ks))

private theorem lastFused {k : α} (drop : consume k = true)
    (h : fused c pc dest (entry k).tag (width k) (entry k).pc pay = true)
    (reject : Region.reject c dest = true) (free : pay = false → i.value = 0) :
    Routed entry width consume pay c i pc dest [k] := by
  have p := fusedPath h reject free
  refine ⟨fusedFee (width k) pay,?_,[],by simp,?_⟩
  · simp [fusedFee,tailFee]; split <;> split <;> decide
  by_cases hit : sig i = (entry k).tag
  · rw [hitEnd entry hit]
    simp only [hit, true_and, landing, drop, ↓reduceIte] at p ⊢
    exact p
  · rw [skipEnd entry hit]
    rw [ite_eq_right (fun a : sig i = (entry k).tag ∧ allowed (width k) i => hit a.1)] at p
    exact p

private theorem lastCompact {k : α} (drop : ¬ consume k = true)
    (gateOk : gate c (entry k) (width k) dest pay = true)
    (h : Region.Compact.finish (fun j => (entry j).tag) (fun j => (entry j).pc) c pc dest k = true)
    (reject : Region.reject c dest = true) (free : pay = false → i.value = 0) :
    Routed entry width consume pay c i pc dest [k] := by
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
    (gateOk : gate c (entry k) (width k) dest pay = true)
    (pos : 0 < (entry k).pc)
    (arm : Region.Compact.arm c pc (entry k).tag ((entry k).pc-1) false = true)
    (rest : Routed entry width consume pay c i (pc+10) dest ks)
    (reject : Region.reject c dest = true) (free : pay = false → i.value = 0) :
    Routed entry width consume pay c i pc dest (k::ks) := by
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

theorem route (ks : List α) (h : dispatchAt entry width consume pay c dest pc ks = true)
    (gates : ∀ k, (consume k || gate c (entry k) (width k) dest pay) = true)
    (reject : Region.reject c dest = true) (free : pay = false → i.value = 0) :
    Routed entry width consume pay c i pc dest ks := by
  induction ks generalizing pc with
  | nil => simp [dispatchAt] at h
  | cons k ks ih =>
    rw [dispatchAt] at h
    by_cases drop : consume k = true
    · rw [ite_eq_left drop,Bool.and_eq_true] at h
      obtain ⟨last,op⟩ := h
      have nil : ks = [] := by simpa using last
      subst ks
      exact lastFused entry width consume drop op reject free
    rw [ite_eq_right drop] at h
    have gateOk : gate c (entry k) (width k) dest pay = true := by simpa [drop] using gates k
    by_cases last : ks = []
    · subst ks
      exact lastCompact entry width consume drop gateOk h reject free
    rw [ite_eq_right (by simpa using last)] at h
    obtain ⟨a,more⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨pos,arm⟩ := Bool.and_eq_true_iff.mp a
    exact viaBranch entry width consume drop gateOk (of_decide_eq_true pos) arm (ih more) reject free

/-- An absent selector cannot reach a handler on a masked entry. This includes
    both possible lengths of the last comparison and all calldata sizes. -/
theorem miss (ks : List α)
    (h : dispatchAt entry width consume false c dest pc ks = true)
    (excludes : ∀ k ∈ ks, (entry k).tag ≠ x)
    (reject : Region.reject c dest = true) :
    ∃ fee ≤ 22*ks.length+8, ∃ xs : List Nat, xs.length ≤ 1 ∧
      Path c i ⟨pc,[x],[]⟩ fee ⟨dest,xs,[]⟩ := by
  induction ks generalizing pc with
  | nil => simp [dispatchAt] at h
  | cons k ks ih =>
    have skip := Ne.symm (excludes k (by simp))
    rw [dispatchAt] at h
    by_cases drop : consume k = true
    · rw [ite_eq_left drop,Bool.and_eq_true] at h
      obtain ⟨last,op⟩ := h
      have nil : ks = [] := by simpa using last
      subst ks
      have p := fusedWith (x := x) (i := i) op reject
      simp only [skip,false_and,↓reduceIte] at p
      exact ⟨_,by simp [fusedFee,tailFee]; split <;> decide,[],by simp,p⟩
    rw [ite_eq_right drop] at h
    by_cases last : ks = []
    · subst ks
      rw [ite_eq_left (by rfl)] at h
      have p := Region.Compact.terminal (i := i) (x := x) (fun j => (entry j).tag)
        (fun j => (entry j).pc) (m := k) (c := c) (pc := pc) (dest := dest) h
      rw [ite_eq_right skip] at p
      exact ⟨22,by simp,[x],by simp,p⟩
    rw [ite_eq_right (by simpa using last)] at h
    obtain ⟨a,more⟩ := Bool.and_eq_true_iff.mp h
    have p := branch (i := i) (x := x) (Bool.and_eq_true_iff.mp a).2
    rw [ite_eq_right skip] at p
    obtain ⟨fee,cap,xs,len,tail⟩ := ih more (fun j hj => excludes j (List.mem_cons_of_mem _ hj))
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
  rule : Compact.Rule := .zero
  pay : Bool := false
  header : (if pay then Region.header c else if mask then Compact.maskEntry c rule &&
              order.all (fun k => rule.accepts (entry k).tag)
            else Region.Compact.entry c fail) = true
  consume : α → Bool := fun _ => false
  checked : Compact.dispatchAt entry (fun k => size (method k)) consume pay c fail
    (if pay then 5 else if mask then 6+rule.width else 9) order = true
  bounded : order.length ≤ 8
  reject : Region.reject c fail = true
  gates : ∀ k, (consume k || Compact.gate c (entry k) (size (method k)) fail pay) = true
  unique : ∀ k j, (entry k).tag = (entry j).tag → k = j
  selectors : ∀ k, methodID (method k).toSignature.canonical = (entry k).tag
  valid : d.valid = true
  methods : d.methods = rows.map method
  names : ∀ k, d.method (method k).name = some (method k)

private theorem Compact.start {α d c} (r : Compact α d c) {i : Input} (free : r.pay = false → i.value = 0) :
    ∃ g ≤ 26, Path c i {} g ⟨if r.pay then 5 else if r.mask then 6+r.rule.width else 9,[sig i],[]⟩ := by
  have h := r.header
  by_cases direct : r.pay = true
  · rw [ite_eq_left direct] at h ⊢
    exact ⟨11,by decide,Region.extract h⟩
  rw [ite_eq_right direct] at h ⊢
  have free := free (by simpa using direct)
  cases mode : r.mask <;> simp only [mode,Bool.false_eq_true,↓reduceIte] at h ⊢
  · exact ⟨26,by decide,Region.Compact.entered h r.reject free⟩
  · have p := Compact.masked (i := i) (Bool.and_eq_true_iff.mp h).1
    rw [r.rule.pass free] at p
    exact ⟨_,by cases r.rule <;> decide,p⟩

private theorem Compact.denyPaid {α d c} (r : Compact α d c) {i : Input} (no : r.pay = false)
    (paid : i.value ≠ 0) (e : Storage.Env) (s : Storage.State) : Finished c i e s 500 true [] s := by
  have h := r.header
  have ok := r.checked
  simp only [no,Bool.false_eq_true,↓reduceIte] at h ok
  cases mode : r.mask <;> simp only [mode,Bool.false_eq_true,↓reduceIte] at h ok
  · exact ⟨20,20,by decide,by decide,Region.Compact.nonpayable h r.reject paid e s⟩
  obtain ⟨head,tags⟩ := Bool.and_eq_true_iff.mp h
  rw [List.all_eq_true] at tags
  have p := Compact.masked (i := i) head
  obtain ⟨cost,cap,xs,len,path⟩ := Compact.miss (i := i) r.entry
    (fun k => size (r.method k)) r.consume r.order ok
    (fun k hk => Compact.Rule.miss (i := i) paid (tags k hk)) r.reject
  have bound : 13 + r.rule.cost + cost ≤ 235 := by
    have := r.bounded
    have : r.rule.cost ≤ 8 := by cases r.rule <;> decide
    omega
  have q := Reached.start (e := e) (s := s) (Storage.Path.ofPure (p.trans path)) bound
  exact q.abort r.reject (by omega) (by decide)

theorem Compact.routePost {α d c l} (post : Postcondition) (r : Compact α d c)
    (handlers : ∀ k, if r.consume k then Handles d c l post (r.method k) (r.entry k).pc (fun _ => [])
      else Handles d c l post (r.method k) (Compact.body (r.entry k).pc (size (r.method k)) r.pay) (fun i => [sig i]))
    (types : ∀ k, if r.consume k then RejectsDirty c (r.method k) (r.entry k).pc false
      else RejectsDirty c (r.method k) (Compact.body (r.entry k).pc (size (r.method k)) r.pay) true) :
    Auto.Routed d l c post := by
  intro i e s env good
  by_cases free : r.pay = false → i.value = 0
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
        by_cases typed : (r.method k).toSignature.accepts (StaticABI.args (r.method k) i) = true
        case neg =>
          refine .inl ⟨?_,?_⟩
          · intro m mem h
            cases only m mem h
            exact typed h.2.2
          · have handle := types k
            split at handle <;> rename_i consumed <;> simp only [consumed,↓reduceIte] at q <;>
              exact handle i e s typed q
        have dec : Decodes (r.method k) i :=
          ⟨eq.trans (r.selectors k).symm,ok,typed⟩
        have h : post (r.method k) i e s := by
          have handle := handlers k
          split at handle <;> rename_i consumed <;> simp only [consumed,↓reduceIte] at q <;>
            exact handle i e s env good dec q
        refine .inr ⟨r.method k,?_,dec,only,h⟩
        rw [r.methods]
        exact List.mem_map_of_mem ((r.same k).mp (List.mem_of_find?_eq_some chosen))
      · simp only [ok,↓reduceIte] at q
        refine .inl ⟨?_,q.abort r.reject (by split <;> simp) (by decide)⟩
        intro m mem h
        cases only m mem h
        exact ok h.2.1
  · have no : r.pay = false := by
      cases h : r.pay
      · rfl
      · exact (free (by simp [h])).elim
    have paid : i.value ≠ 0 := fun h => free (fun _ => h)
    exact .inl ⟨fun _ _ h => paid h.2.1.1,r.denyPaid no paid e s⟩

theorem Compact.runtime {α d c l} (r : Compact α d c)
    (handlers : ∀ k, if r.consume k then Auto.Handler d c l (r.method k) (r.entry k).pc
      else Compact.Handler d c l (r.method k) (Compact.body (r.entry k).pc (size (r.method k)) r.pay))
    (types : ∀ k, if r.consume k then RejectsDirty c (r.method k) (r.entry k).pc false
      else RejectsDirty c (r.method k) (Compact.body (r.entry k).pc (size (r.method k)) r.pay) true) :
    Runtime d l c := by
  refine r.routePost (Named d l c) ?_ types
  intro k
  have h := handlers k
  split <;> rename_i h₁ <;> simp only [h₁,↓reduceIte] at h <;>
    exact Handles.named r.valid (r.names k) h

end FormalEVM.IR.Auto
