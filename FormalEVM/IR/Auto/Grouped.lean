import FormalEVM.IR.Auto.Preload

namespace FormalEVM.IR.Auto
open EVM Region StaticABI

namespace Grouped
variable {α : Type} (entry : α → Bucket.Method) (width : α → Nat) (consume : α → Bool)
variable {pc limit bad : Nat} {i : Input} {c : Bytes} {filterSizes : Bool}

/-- An increasing series of minimum lengths. Either jump straight to
    rejection, or replace a short input's selector by zero for all later
    comparisons, including the terminal XOR. -/
def test (filterSizes : Bool) (c : Bytes) (bad pc lower n : Nat) :=
  if lower = n then true else if filterSizes then
    sees c pc [.lit 1 (n-1),.op 0x36,.op 0x11,.op 0x02]
  else sees c pc [.lit 1 n,.op 0x36,.op 0x10] && Compact.tailCheck c (pc+4) bad false

def advance (filterSizes : Bool) (pc lower n : Nat) :=
  if lower = n then pc else pc + if filterSizes then 5 else 7

def fee (filterSizes : Bool) (lower n : Nat) :=
  if lower = n then 0 else if filterSizes then 13 else 21

def budget (filterSizes : Bool) : Nat → List α → Nat
  | _, [] => 0
  | lower, k :: ks => fee filterSizes lower (width k) + 22 + budget filterSizes (width k) ks

def dispatch (filterSizes : Bool) (c : Bytes) (bad : Nat) : Nat → Nat → List α → Bool
  | _, _, [] => false
  | pc, lower, k::ks =>
    let n := width k
    let site := advance filterSizes pc lower n
    decide (lower ≤ n ∧ (filterSizes = true → (entry k).tag ≠ 0)) &&
      test filterSizes c bad pc lower n &&
      if ks.isEmpty then consume k && Compact.fused c site bad (entry k).tag 4 (entry k).pc false true
      else !consume k && decide (0 < (entry k).pc) &&
        Region.Compact.arm c site (entry k).tag ((entry k).pc-1) false &&
        dispatch filterSizes c bad (site+10) n ks

private theorem monotone (ks : List α) (ok : dispatch entry width consume filterSizes c bad pc limit ks = true)
    {j : α} (mem : j ∈ ks) : limit ≤ width j := by
  induction ks generalizing pc limit with
  | nil => simp at mem
  | cons k ks ih =>
    rw [dispatch,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨⟨le,_⟩,_⟩,rest⟩ := ok
    rcases List.mem_cons.mp mem with rfl|h
    · exact le
    · have more : ks ≠ [] := List.ne_nil_of_mem h
      rw [ite_eq_right (by simpa using more),Bool.and_eq_true] at rest
      exact Nat.le_trans le (ih rest.2 h)

def word (filterSizes : Bool) (lower : Nat) (i : Input) : Nat :=
  if filterSizes = true ∧ (i.value ≠ 0 ∨ i.data.length < lower) then 0 else sig i

private theorem pass {n : Nat} (le : limit ≤ n) (ok : test filterSizes c bad pc limit n = true)
    (reject : Region.reject c bad = true) (free : filterSizes = true ∨ i.value = 0)
    (prev : filterSizes = true ∨ limit ≤ i.data.length) :
    Path c i ⟨pc,[word filterSizes limit i],[]⟩ (fee filterSizes limit n)
      ⟨if filterSizes = true ∨ n ≤ i.data.length then advance filterSizes pc limit n else bad,
        [word filterSizes n i],[]⟩ := by
  by_cases same : limit = n
  · subst n
    simp only [fee,advance,prev,↓reduceIte]
    exact .refl _
  cases filterSizes
  · simp only [test,same,Bool.false_eq_true,↓reduceIte] at ok
    have free := free.resolve_left (by decide)
    have p := Compact.checkSize (i := i) ok reject (fun _ => free)
    have eq : allowed n i ↔ n ≤ i.data.length := by simp [allowed,free]
    simp only [eq] at p
    simp only [advance,fee,word,same,Bool.false_eq_true,false_and,false_or,↓reduceIte]
    exact p
  simp only [test,same,↓reduceIte,sees,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨a,v⟩,b,d,m,_⟩ := ok
  simp only [fee,advance,same,true_or,↓reduceIte]
  let x := word true limit i
  refine Path.first (Proof.Steps.push1 a v) (by simp) ?_
  refine Path.first (g := 2) (b := ⟨pc+3,[i.data.length,n-1,x],[]⟩) ?_ (by simp) ?_
  · simp only [step,b,x]
  refine Path.first (g := 3) (b := ⟨pc+4,[flag (i.data.length > n-1),x],[]⟩) ?_ (by simp) ?_
  · simp only [step,d]
  refine Path.first (g := 5) ?_ (by simp) (.refl _)
  have small : sig i < modulus := Nat.lt_trans (show sig i < 2^32 from read_lt 4 _) (by decide)
  by_cases unpaid : i.value = 0
  case neg => simp [step,m,x,word,unpaid]
  by_cases ready : n ≤ i.data.length
  · simp [step,m,x,word,unpaid,flag,show i.data.length > n-1 by omega,
      Nat.not_lt.mpr ready,Nat.not_lt.mpr (Nat.le_trans le ready),Nat.mod_eq_of_lt small]
  simp [step,m,x,word,flag,show ¬ i.data.length > n-1 by omega,Nat.lt_of_not_ge ready]

def Routed (filterSizes : Bool) (c : Bytes) (i : Input) (bad pc limit : Nat) (ks : List α) : Prop :=
  ∃ g ≤ budget width filterSizes limit ks + 1,
    ((∀ j ∈ ks, sig i = (entry j).tag → ¬ allowed (width j) i) ∧
      ∃ xs : List Nat, xs.length ≤ 1 ∧ Path c i ⟨pc,[word filterSizes limit i],[]⟩ g ⟨bad,xs,[]⟩) ∨
    (∃ k ∈ ks, sig i = (entry k).tag ∧ allowed (width k) i ∧
      Path c i ⟨pc,[word filterSizes limit i],[]⟩ g ⟨(entry k).pc,if consume k then [] else [sig i],[]⟩)

/-- Each rejection includes the reason that every remaining ABI method
    fails. No assumptions are made about input length or trailing bytes. -/
theorem route (ks : List α)
    (ok : dispatch entry width consume filterSizes c bad pc limit ks = true)
    (reject : Region.reject c bad = true)
    (free : filterSizes = true ∨ i.value = 0) (prev : filterSizes = true ∨ limit ≤ i.data.length) :
    Routed entry width consume filterSizes c i bad pc limit ks := by
  induction ks generalizing pc limit with
  | nil => simp [dispatch] at ok
  | cons k ks ih =>
    rw [dispatch,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨⟨le,nz⟩,gate⟩,rest⟩ := ok
    have p := pass le gate reject free prev
    unfold Routed
    rw [budget]
    by_cases ready : filterSizes = true ∨ width k ≤ i.data.length
    case neg =>
      rw [ite_eq_right ready] at p
      refine ⟨_,?_,.inl ⟨?_,[word filterSizes (width k) i],by simp,p⟩⟩
      · omega
      intro j mem _ a
      apply ready
      right
      rcases List.mem_cons.mp mem with rfl | h
      · exact a.2
      · have more : ks ≠ [] := List.ne_nil_of_mem h
        rw [ite_eq_right (by simpa using more),Bool.and_eq_true] at rest
        exact Nat.le_trans (monotone entry width consume ks rest.2 h) a.2
    rw [ite_eq_left ready] at p
    have matched : word filterSizes (width k) i = (entry k).tag ↔
        sig i = (entry k).tag ∧ allowed (width k) i := by
      by_cases unpaid : i.value = 0
      case neg =>
        have on := free.resolve_right unpaid
        simp [word,allowed,on,unpaid,Ne.symm (nz on)]
      by_cases enough : width k ≤ i.data.length
      · simp [word,allowed,enough,Nat.not_lt.mpr enough,unpaid]
      have on := ready.resolve_right enough
      simp [word,on,Nat.lt_of_not_ge enough,Ne.symm (nz on),allowed,enough]
    by_cases last : ks = []
    · subst ks
      rw [ite_eq_left (by rfl),Bool.and_eq_true] at rest
      have ending := Compact.fusedWith (x := word filterSizes (width k) i) (i := i) rest.2 reject
      simp only [true_or,and_true] at ending
      by_cases hit : word filterSizes (width k) i = (entry k).tag
      · rw [ite_eq_left hit] at ending
        refine ⟨fee filterSizes limit (width k) + 19,?_,.inr ⟨k,by simp,(matched.mp hit).1,(matched.mp hit).2,?_⟩⟩
        · omega
        rw [ite_eq_left rest.1]
        exact p.trans ending
      · rw [ite_eq_right hit] at ending
        refine ⟨_,?_,.inl ⟨?_,[],by simp,p.trans ending⟩⟩
        · change fee filterSizes limit (width k) + 19 ≤ _; omega
        intro j mem eq a
        rw [List.mem_singleton.mp mem] at eq a
        exact hit (matched.mpr ⟨eq,a⟩)
    rw [ite_eq_right (by simpa using last),Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,
        decide_eq_true_eq] at rest
    obtain ⟨⟨⟨keep,pos⟩,arm⟩,more⟩ := rest
    have branch := Compact.branch (x := word filterSizes (width k) i) (i := i) arm
    by_cases hit : word filterSizes (width k) i = (entry k).tag
    · rw [ite_eq_left hit] at branch
      obtain ⟨eq,accept⟩ := matched.mp hit
      have dest := Region.Compact.atJumpdest (x := sig i) (i := i)
        (of_decide_eq_true (Bool.and_eq_true_iff.mp arm).2)
      rw [Nat.sub_add_cancel pos] at dest
      refine ⟨fee filterSizes limit (width k) + 22 + 1,?_,.inr ⟨k,by simp,eq,accept,?_⟩⟩
      · omega
      rw [ite_eq_right (by simpa using keep)]
      have arrival := p.trans branch
      rw [hit.trans eq.symm] at arrival
      exact arrival.trans dest
    rw [ite_eq_right hit] at branch
    obtain ⟨cost,cap,h⟩ := ih more ready
    refine ⟨fee filterSizes limit (width k) + 22 + cost,by omega,?_⟩
    rcases h with ⟨miss,xs,len,path⟩ | ⟨j,mem,eq,allowed,path⟩
    · refine .inl ⟨?_,xs,len,(p.trans branch).trans path⟩
      intro j mem
      rcases List.mem_cons.mp mem with rfl|h
      · exact fun eq a => hit (matched.mpr ⟨eq,a⟩)
      exact miss j h
    exact .inr ⟨j,List.mem_cons_of_mem _ mem,eq,allowed,(p.trans branch).trans path⟩

/-- A zero-argument selector ending in a nonzero byte cannot be matched
    by EVM zero padding. All other methods need their actual ABI size. -/
def threshold (m : DSL.Method) (tag : Nat) :=
  if size m = 4 ∧ tag % 256 ≠ 0 then 0 else size m

theorem align {m : DSL.Method} {tag : Nat} (hit : sig i = tag) :
    allowed (threshold m tag) i ↔ allowed (size m) i := by
  unfold threshold
  split
  · next h =>
    have length := Region.Compact.fullSelector (i := i) (by rw [hit]; exact h.2)
    simp [allowed,h.1,length]
  · rfl

end Grouped

/-- Grouping is a scheduling choice. All ABI and handler obligations
    remain in source order and refer to the same bytes. -/
structure Grouped (α : Type) (d : DSL.Contract) (c : Bytes) where
  rows : List α
  order : List α
  same : ∀ k, k ∈ order ↔ k ∈ rows
  entry : α → Bucket.Method
  method : α → DSL.Method
  fail : Nat
  consume : α → Bool
  floor : Nat := 0
  rule : Compact.Rule := .zero
  filterSizes : Bool := false
  filterValue : Bool := false
  header : (if filterValue then filterSizes && decide (floor = 0) && Compact.maskEntry c .zero
    else if floor = 0 then Region.Compact.entry c fail else
    Compact.uniformEntry c floor rule && order.all (fun k => rule.accepts (entry k).tag) &&
    Compact.dispatch entry (fun _ => 4) consume c fail (11+rule.width) order && decide (order.length ≤ 8)) = true
  checked : Grouped.dispatch entry (fun k => Grouped.threshold (method k) (entry k).tag) consume filterSizes c fail
    (if filterValue then 8 else if floor = 0 then 9 else 11+rule.width) floor order = true
  bounded : (if filterValue then 21 else if floor = 0 then 26 else 24+rule.cost) +
    Grouped.budget (fun k => Grouped.threshold (method k) (entry k).tag) filterSizes floor order + 1 ≤ 235
  reject : Region.reject c fail = true
  unique : ∀ k j, (entry k).tag = (entry j).tag → k = j
  selectors : ∀ k, methodID (method k).toSignature.canonical = (entry k).tag
  valid : d.valid = true
  methods : d.methods = rows.map method
  names : ∀ k, d.method (method k).name = some (method k)

private theorem Grouped.gate {α d c} (r : Grouped α d c) {i : Input}
    (ok : r.filterValue = true ∨ allowed r.floor i) :
    Path c i {} (if r.filterValue then 21 else if r.floor = 0 then 26 else 24+r.rule.cost)
      ⟨if r.filterValue then 8 else if r.floor = 0 then 9 else 11+r.rule.width,
        [Grouped.word r.filterSizes r.floor i],[]⟩ := by
  have h := r.header
  by_cases mask : r.filterValue = true
  · simp only [mask,↓reduceIte,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨sizes,z⟩,head⟩ := h
    by_cases empty : i.value = 0 <;>
      simpa [mask,Grouped.word,sizes,z,empty,Compact.Rule.result,Compact.Rule.width,Compact.Rule.cost]
        using Compact.masked (i := i) head
  have ok := ok.resolve_left mask
  simp only [mask,Bool.false_eq_true,↓reduceIte,Grouped.word,ok.1,ne_eq,not_true_eq_false,false_or,
    Nat.not_lt.mpr ok.2,and_false] at h ⊢
  by_cases z : r.floor = 0 <;> simp only [z,↓reduceIte] at h ⊢
  · exact Region.Compact.entered h r.reject ok.1
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨head,_⟩,_⟩,_⟩ := h
  simpa only [r.rule.pass (Compact.guard_zero.mpr ok)] using Compact.uniformMask (i := i) head

private theorem Grouped.deny {α d c} (r : Grouped α d c) {i : Input}
    (no : ¬ (r.filterValue = true ∨ allowed r.floor i)) (e : Storage.Env) (s : Storage.State) :
    Finished c i e s 500 true [] s := by
  have h := r.header
  rw [ite_eq_right (fun mask => no (.inl mask))] at h
  have no : ¬ allowed r.floor i := fun valid => no (.inr valid)
  by_cases z : r.floor = 0
  · rw [ite_eq_left z] at h
    have paid : i.value ≠ 0 := fun he => no ⟨he, by rw [z]; omega⟩
    exact ⟨20,20,by decide,by decide,Region.Compact.nonpayable h r.reject paid e s⟩
  simp only [z,↓reduceIte,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨head,tags⟩,check⟩,bound⟩ := h
  have p := Compact.uniformMask (i := i) head
  have invalid := mt Compact.guard_zero.mp no
  obtain ⟨cost,cap,xs,len,path⟩ := Compact.miss (i := i) r.entry
    (fun _ => 4) r.consume r.order check
    (fun k hk => Compact.Rule.miss (i := i) invalid (tags k hk)) r.reject
  have max : r.rule.cost ≤ 8 := by cases r.rule <;> decide
  have q := Reached.start (e := e) (s := s) (Storage.Path.ofPure (p.trans path))
    (show 24 + r.rule.cost + cost ≤ 235 by omega)
  exact q.abort r.reject (by omega) (by decide)

theorem Grouped.routePost {α d c l} (post : Postcondition) (r : Grouped α d c)
    (handlers : ∀ k, if r.consume k then Handles d c l post (r.method k) (r.entry k).pc (fun _ => [])
      else Handles d c l post (r.method k) (r.entry k).pc (fun i => [sig i]))
    (types : ∀ k, if r.consume k then RejectsDirty c (r.method k) (r.entry k).pc false
      else RejectsDirty c (r.method k) (r.entry k).pc true) :
    Auto.Routed d l c post := by
  intro i e s env good
  by_cases openGate : r.filterValue = true ∨ allowed r.floor i
  case neg =>
    refine .inl ⟨?_,r.deny openGate e s⟩
    intro m member h
    rw [r.methods] at member
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp member
    have hit := h.1.trans (r.selectors k)
    have low := Grouped.monotone _ _ _ _ r.checked ((r.same k).mpr hk)
    exact openGate (.inr ⟨h.2.1.1,Nat.le_trans low ((Grouped.align hit).mpr h.2.1).2⟩)
  have ok : r.filterSizes = true ∨ allowed r.floor i := by
    rcases openGate with on|good
    · have h := r.header
      simp only [on,↓reduceIte,Bool.and_eq_true] at h
      exact .inl h.1.1
    · exact .inr good
  obtain ⟨cost,cap,next⟩ := Grouped.route r.entry
    (fun k => Grouped.threshold (r.method k) (r.entry k).tag)
    r.consume r.order r.checked r.reject (ok.imp_right And.left) (ok.imp_right And.right)
  have pre := r.gate openGate
  have bound : (if r.filterValue then 21 else if r.floor = 0 then 26 else 24+r.rule.cost) + cost ≤ 235 := by
    have := r.bounded
    omega
  rcases next with ⟨miss,xs,len,path⟩ | ⟨k,mem,eq,accepted,path⟩
  · have q := Reached.start (e := e) (s := s) (Storage.Path.ofPure (pre.trans path)) bound
    refine .inl ⟨?_,q.abort r.reject (by omega) (by decide)⟩
    intro m member h
    rw [r.methods] at member
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp member
    have hit := h.1.trans (r.selectors k)
    exact miss k ((r.same k).mpr hk) hit ((Grouped.align hit).mpr h.2.1)
  have q := Reached.start (e := e) (s := s) (Storage.Path.ofPure (pre.trans path)) bound
  have only : ∀ m ∈ d.methods, Decodes m i → r.method k = m := by
    intro m member h
    rw [r.methods] at member
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp member
    rw [r.unique k j (eq.symm.trans (h.1.trans (r.selectors j)))]
  by_cases typed : (r.method k).toSignature.accepts (StaticABI.args (r.method k) i) = true
  case neg =>
    refine .inl ⟨?_,?_⟩
    · intro m member h
      cases only m member h
      exact typed h.2.2
    have handle := types k
    split at handle <;> rename_i consumed <;> simp only [consumed,↓reduceIte] at q <;>
      exact handle i e s typed q
  have dec : Decodes (r.method k) i :=
    ⟨eq.trans (r.selectors k).symm,(Grouped.align eq).mp accepted,typed⟩
  have h : post (r.method k) i e s := by
    have handle := handlers k
    split at handle <;> rename_i consumed <;> simp only [consumed,↓reduceIte] at q <;>
      exact handle i e s env good dec q
  refine .inr ⟨r.method k,?_,dec,only,h⟩
  rw [r.methods]
  exact List.mem_map_of_mem ((r.same k).mp mem)

theorem Grouped.runtime {α d c l} (r : Grouped α d c)
    (handlers : ∀ k, if r.consume k then Auto.Handler d c l (r.method k) (r.entry k).pc
      else Compact.Handler d c l (r.method k) (r.entry k).pc)
    (types : ∀ k, if r.consume k then RejectsDirty c (r.method k) (r.entry k).pc false
      else RejectsDirty c (r.method k) (r.entry k).pc true) :
    Runtime d l c := by
  refine r.routePost (Named d l c) ?_ types
  intro k
  have h := handlers k
  split <;> rename_i h₁ <;> simp only [h₁,↓reduceIte] at h <;>
    exact Handles.named r.valid (r.names k) h

end FormalEVM.IR.Auto
