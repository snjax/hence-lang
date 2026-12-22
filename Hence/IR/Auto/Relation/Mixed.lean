import Hence.IR.Auto.Relation.Runtime
import Hence.IR.Auto.Batch

/-! Disjoint storage decoding for an ordinary Auto layout and a single indexed relation.
    Successful methods can update both projections. The source is executed exactly once,
    with the same arguments, invariant, outcome and event sequence as a single transition. -/

namespace Hence.IR.Auto.Relation
open EVM

/-- The complementary projection is opaque while proving per-key arithmetic. -/
def blend (a b : DSL.State) : DSL.State
  | .relation k x y => b (.relation k x y)
  | key => a key

@[simp] theorem blend.scalar (a b : DSL.State) (k : String) :
    blend a b (.scalar k) = a (.scalar k) := rfl
@[simp] theorem blend.field (a b : DSL.State) (k : String) (x : Nat) :
    blend a b (.field k x) = a (.field k x) := rfl
@[simp] theorem blend.relation (a b : DSL.State) (k : String) (x y : Nat) :
    blend a b (.relation k x y) = b (.relation k x y) := rfl

def Separate (d : DSL.Contract) :=
  ∀ a b, d.invariant (blend a b) ↔ d.invariant a

def JointWrites (l : Layout) (name : String) (cap : Nat)
    (s t : Storage.State) (b : DSL.State) :=
  ∃ p, Writes cap name s p b ∧ Preserves l p t

def Mixed (d : DSL.Contract) (l : Layout) (name : String) (cap : Nat) :=
  PostWith (JointWrites l name cap) d l name cap

variable {d : DSL.Contract} {l : Layout} {s p t : Storage.State} {name : String} {cap : Nat}
  {c : Bytes} {m : DSL.Method} {i : Input} {e : Storage.Env}

theorem unblended : blend (state l s) (decode l name s) = decode l name s := by
  funext k; cases k <;> rfl

def confined (l : Layout) := l.all fun p => match p.2 with
  | .bank base => decide (base + 2^160 ≤ index 0)
  | .direct k => decide (k < index 0)
  | _ => false

theorem intact (bound : confined l = true) (low : Preserves l p t)
    (k : Nat) (high : index 0 ≤ k) : t.current k = p.current k := by
  apply low
  rintro (inside|⟨⟨_,base⟩,h,_,_⟩)
  · obtain ⟨⟨_,loc⟩,mem,hit⟩ := List.mem_flatMap.mp inside
    have := List.all_eq_true.mp bound _ mem
    cases loc <;> simp_all <;> omega
  · obtain ⟨⟨_,loc⟩,mem,hit⟩ := List.mem_filterMap.mp h
    have := List.all_eq_true.mp bound _ mem
    cases loc <;> simp_all <;> omega

theorem Valid.high {a : Table} {r q : Memory} (ok : Valid cap r a)
    (high : ∀ k, index 0 ≤ k → q k = r k) : Valid cap q a := by
  have same := high top (by decide)
  have idx (x) := high (index x) (by simp [index])
  have loc (i x) := high (slot i x) (by unfold slot index; omega)
  refine ⟨ok.allowed,?_,?_,?_,?_,?_,ok.width⟩
  · rw [same]; exact ok.size
  · simp only [same,idx]; exact ok.bound
  · simp only [idx]; exact ok.unique
  · simp only [same,loc]; exact ok.clear
  · simp only [read,idx,loc]; exact ok.exact

theorem complete {entries r args} (valid : d.valid = true) (found : d.method m.name = some m)
    (caller : e.Valid) (ok : Sound d l name cap s) (bound : confined l = true)
    (sep : Separate d) (pre : Sound d l name cap p) (frame : Writes cap name s p (decode l name p))
    (start : state l p = state l s) (receipt : Settles c i e s m r t d.errors entries)
    (inputs : StaticABI.args m i = args)
    (result : t.Valid ∧ Meets m
      {args, sender := e.caller, read := blend (state l p) (decode l name s), static := e.static}
      d (blend (state l p) (decode l name s)) (blend (state l t) (decode l name p)) r entries)
    (preserved : Preserves l p t) : Mixed d l name cap c m i e s := by
  intro _
  have high := intact bound preserved
  have transfer : decode l name t = blend (state l t) (decode l name p) := by
    funext k
    cases k with
    | scalar | field => rfl
    | relation k x y =>
      simp only [blend.relation,decode,read,high (index y) (by simp [index]),
        high (slot (p.current (index y)) x) (by unfold slot index; omega)]
  cases inputs
  obtain ⟨width,res⟩ := result
  rw [start,unblended,←transfer] at res
  have admission := admitted valid found caller ok res
  have inv : d.invariant (decode l name t) := by
    unfold Meets at res; split at res
    · contradiction
    obtain ⟨_,_,proof⟩ := res
    unfold DSL.Plan.realizes at proof
    split at proof
    · exact proof ▸ ok.invariant
    · exact proof.2
  refine .inl ⟨r,t,entries,admission,⟨⟨width,?_⟩,inv,?_⟩,receipt,p,?_,preserved⟩
  · exact (sep _ (decode l name t)).mp (unblended.symm ▸ inv)
  · rw [transfer]; exact pre.registry.high high
  · rw [transfer]; exact frame

theorem ordinary {l : Layout} {s t : Storage.State} (bound : confined l = true)
    (frame : ∀ k, k < index 0 → t.current k = s.current k) : state l t = state l s := by
  funext key
  cases key with
  | scalar k =>
    simp only [state]
    cases h : l.lookup k with
    | none => rfl
    | some loc =>
      have mem : (k,loc) ∈ l := by obtain ⟨_,_,eq,_⟩ := List.lookup_eq_some_iff.mp h; rw [eq]; simp
      have := List.all_eq_true.mp bound _ mem
      cases loc <;> simp_all
  | relation _ _ _ => rfl
  | field k owner =>
    simp only [state]
    cases h : (banks l).lookup k with
    | none => rfl
    | some base =>
      have mem : (k,base) ∈ banks l := by obtain ⟨_,_,eq,_⟩ := List.lookup_eq_some_iff.mp h; rw [eq]; simp
      obtain ⟨⟨_,loc⟩,found,eq⟩ := List.mem_filterMap.mp mem
      have ok := List.all_eq_true.mp bound _ found
      cases loc <;> simp_all
      split <;> first | rfl | apply frame; omega


/-- High words are clear after every accepted constructor allocation. -/
theorem starts (capOK : cap ≤ capacity) (ok : Good d l s)
    (high : ∀ k, index 0 ≤ k → s.current k = 0) :
    decode l name s = state l s ∧ Sound d l name cap s := by
  have same : decode l name s = state l s := by
    funext k
    cases k with
    | scalar | field => rfl
    | relation k x y =>
      simp [decode,read,state,high (index y) (by simp [index]),high (slot 0 x) (by unfold slot index; omega)]
  refine ⟨same,ok,by rw [same]; exact ok.2,?_⟩
  rw [same]
  exact (initial capOK).high high

def Initialized (d : DSL.Contract) (entry : DSL.Method) (l : Layout) (name : String)
    (cap : Nat) (bs : Batch.Schedule) :=
  ∀ sender addr access args, sender < 2^160 → entry.toSignature.accepts args = true →
    Batch.Pairwise.clean bs.distinct sender args = true →
    let s := Batch.apply sender args (bs.atSender sender args) (Deployment.initial addr access)
    DSL.Source.Factory.initializes ⟨⟨d,[]⟩,entry⟩ sender args [] {result := .success 0} (decode l name s)
      ∧ Sound d l name cap s

structure Installed (raw : List Nat) (d : DSL.Contract) (entry : DSL.Method) (l : Layout)
    (name : String) (cap : Nat) (bs : Batch.Schedule) (init rt : Bytes) : Prop where
  proof : Constructed raw d entry l bs init rt (Routed d l rt (Mixed d l name cap rt))
  declared : d.relations = [name]
  bound : 0 < cap ∧ cap ≤ capacity
  separated : confined l = true
  initializes : Initialized d entry l name cap bs

theorem install {raw entry bs init rt}
    (v : Constructed raw d entry l bs init rt (Routed d l rt (Mixed d l name cap rt)))
    (declared : d.relations = [name]) (bound : 0 < cap ∧ cap ≤ capacity)
    (conf : confined l = true) : Installed raw d entry l name cap bs init rt := by
  refine ⟨v,declared,bound,conf,?_⟩
  intro sender addr access args caller accept clean
  dsimp only
  obtain ⟨created,ok⟩ := v.initializes sender addr access args caller accept clean
  suffices h : Preserves l (Deployment.initial addr access)
      (Batch.apply sender args (bs.atSender sender args) (Deployment.initial addr access)) by
    obtain ⟨same,sound⟩ := starts (name := name) bound.2 ok (intact conf h)
    exact ⟨same.symm ▸ created,sound⟩
  intro k free
  refine Batch.untouched ?_
  rw [Batch.Schedule.atSender,List.map_append,List.mem_append,List.map_map]
  rintro (field | fixed)
  · obtain ⟨b,hb,eq⟩ := List.mem_map.mp field
    obtain ⟨inside,fit⟩ := v.fields b hb
    obtain ⟨p,member,base⟩ := List.mem_map.mp inside
    have valid := (v.safe sender args caller accept clean).2 b hb
    change Genesis.Endow.key (b.owner.value sender _) b.key = k at eq
    rw [Genesis.Endow.address valid fit,←base] at eq
    exact free (.inr ⟨p,member,by omega⟩)
  · exact free (.inl (v.inBounds k fixed))

end Hence.IR.Auto.Relation
