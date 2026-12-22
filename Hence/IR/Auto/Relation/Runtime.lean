import Hence.IR.Auto.RelationSource
import Hence.IR.Auto.Deploy

/-! The relation decoder is independent of warm slots, environment and gas. The table is
    zero outside the two declared address domains. Exhaustion is allowed only for a real
    successful source transition that requires a new positive column. -/
namespace Hence.IR.Auto.Relation
open EVM Proof.Inventory.Boot

def decode (l : Layout) (name : String) (s : Storage.State) : DSL.State
  | .relation k a b => if k = name ∧ Addr a ∧ Addr b then read s.current a b else 0
  | key => state l s key

def input (l : Layout) (name : String) (s : Storage.State) (e : Storage.Env)
    (m : DSL.Method) (i : Input) : DSL.Context :=
  {read := decode l name s, sender := e.caller, static := e.static, args := StaticABI.args m i}

structure Sound (d : DSL.Contract) (l : Layout) (name : String) (cap : Nat)
    (s : Storage.State) : Prop where
  ordinary : Good d l s
  invariant : d.invariant (decode l name s)
  registry : Valid cap s.current (table name (decode l name s))

def Admitted (d : DSL.Contract) (l : Layout) (name : String) (m : DSL.Method)
    (i : Input) (e : Storage.Env) (s : Storage.State) (r : DSL.Result) (b : DSL.State)
    (entries : List Occurrence := []) :=
  ∃ trace, d.admits m.name (input l name s e m i) [] ⟨r,trace⟩ b ∧ Visible d r trace entries

def Writes (cap : Nat) (name : String) (s t : Storage.State) (b : DSL.State) : Prop :=
  t.current = s.current ∨
  ∃ x y, Addr x ∧ Addr y ∧
    let n := table name b x y
    store cap s.current x y n = some t.current ∧ Frame s.current t.current x y n

def Required (cap : Nat) (name : String) (s : Storage.State) (b : DSL.State) : Prop :=
  ∃ x y, Addr x ∧ Addr y ∧ Full cap s.current y (table name b x y) ∧
    ¬Covered cap s.current (table name b)

def PostWith (frame : Storage.State → Storage.State → DSL.State → Prop) (d : DSL.Contract) (l : Layout) (name : String) (cap : Nat) (code : Bytes) :
    Postcondition := fun m i e s => Sound d l name cap s →
  (∃ r t entries, Admitted d l name m i e s r (decode l name t) entries ∧
    Sound d l name cap t ∧ Settles code i e s m r t d.errors entries ∧
    frame s t (decode l name t)) ∨
  (∃ n b entries bound, Admitted d l name m i e s (.success n) b entries ∧
    Required cap name s b ∧ e.static = false ∧ Finished code i e s bound true [] s)

def Post (d : DSL.Contract) (l : Layout) (name : String) (cap : Nat) :=
  PostWith (Writes cap name) d l name cap

def bounded (l : Layout) := l.all fun
  | (_, .bank base) => decide (base + 2^160 ≤ index 0)
  | _ => false

private theorem scalar {l : Layout} (bound : bounded l = true) (s : Storage.State) (k : String) :
    state l s (.scalar k) = 0 := by
  simp only [state]
  cases h : l.lookup k with
  | none => rfl
  | some loc =>
    have mem : (k,loc) ∈ l := by obtain ⟨_,_,eq,_⟩ := List.lookup_eq_some_iff.mp h; rw [eq]; simp
    have := List.all_eq_true.mp bound _ mem
    cases loc <;> simp_all

theorem low {l : Layout} {s t : Storage.State} (bound : bounded l = true)
    (frame : ∀ k, k < index 0 → t.current k = s.current k) : state l t = state l s := by
  funext key
  cases key with
  | scalar k => rw [scalar bound,scalar bound]
  | relation _ _ _ => rfl
  | field k owner =>
    simp only [state]
    cases h : (banks l).lookup k with
    | none => rfl
    | some base =>
      have mem : (k,base) ∈ banks l := by obtain ⟨_,_,eq,_⟩ := List.lookup_eq_some_iff.mp h; rw [eq]; simp
      obtain ⟨⟨_,loc⟩,found,eq⟩ := List.mem_filterMap.mp mem
      have ok := List.all_eq_true.mp bound _ found
      cases loc <;> simp at ok
      simp at ok eq
      obtain ⟨_,rfl⟩ := eq
      simp only; split <;> first | rfl | apply frame; omega

theorem zero {l : Layout} (bound : bounded l = true) (name : String) (addr access) :
    decode l name (Deployment.initial addr access) = DSL.empty := by
  funext key
  cases key with
  | scalar k => exact scalar bound _ _
  | relation _ _ _ => simp [decode,read,Deployment.initial,DSL.empty]
  | field k owner => simp [decode,state,Deployment.initial,DSL.empty]; split <;> simp

structure Verified (raw : List Nat) (d : DSL.Contract) (l : Layout) (name : String)
    (cap : Nat) (xs : Genesis) (init rt : Bytes) : Prop where
  source : DSL.Source.Translation raw ⟨d,[]⟩
  declared : d.relations = [name]
  bound : 0 < cap ∧ cap ≤ capacity
  separated : bounded l = true
  creation : ∀ sender addr value gas access,
    Deployment.run init sender addr value gas access =
      Genesis.receipt xs (Auto.slot l) init rt sender addr value gas access
  initializes : ∀ sender addr access, sender < 2^160 →
    let s := Genesis.apply (Auto.slot l) xs sender (Deployment.initial addr access)
    d.initializes sender [] {result := .success 0} (decode l name s) ∧ Sound d l name cap s
  runtime : Routed d l rt (Post d l name cap rt)
  inBounds : ∀ x ∈ xs.targets, Auto.slot l x ∈ occupied l
  fields : ∀ x ∈ xs.endowed, Genesis.Endow.base x.1 ∈ (banks l).map Prod.snd ∧
    Genesis.Endow.base x.1 + 2^160 ≤ index 0

variable {name : String} {cap x y n : Nat} {d : DSL.Contract} {l : Layout}
  {m : DSL.Method} {i : Input} {e : Storage.Env} {s t : Storage.State} {b : DSL.State}

theorem Sound.same (ok : Sound d l name cap s)
    (same : t.current = s.current) (low : state l t = state l s) :
    decode l name t = decode l name s ∧ Sound d l name cap t := by
  have h : decode l name t = decode l name s := by
    funext k
    cases k <;> simp [decode,low,same]
  exact ⟨h,⟨⟨by unfold Storage.State.Valid; rw [same]; exact ok.ordinary.1,
    by rw [low]; exact ok.ordinary.2⟩,by rw [h]; exact ok.invariant,
    by rw [h,same]; exact ok.registry⟩⟩

theorem admitted {entries r} (valid : d.valid = true) (found : d.method m.name = some m)
    (caller : e.Valid) (ok : Sound d l name cap s)
    (w : Meets m (input l name s e m i) d (decode l name s) b r entries) :
    Admitted d l name m i e s r b entries := by
  unfold Meets at w
  split at w
  · contradiction
  next p h =>
    obtain ⟨eq,visible,plan⟩ := w
    refine ⟨p.trace,?_,visible⟩
    unfold DSL.Contract.admits
    rw [found]
    refine ⟨valid,decide_eq_true caller.1,ok.invariant,p,h,?_,plan⟩
    rw [←eq]

def assigned (a : DSL.State) (name : String) (x y n : Nat) : DSL.State :=
  fun k => if k = .relation name x y then n else a k

theorem assigned.equations (a : DSL.State) (name : String) (x y n : Nat) :
    DSL.Equations [.assign (.relation name x y) n] a (assigned a name x y n) := by
  intro k
  by_cases h : k = .relation name x y
  · subst k; simp [DSL.equation,DSL.Update.target,DSL.Equation.holds,assigned]
  simp [DSL.equation,DSL.Update.target,DSL.Equation.holds,assigned,h,Ne.symm h]

theorem assigned.debit (a : DSL.State) (name : String) (x y n : Nat) (enough : n ≤ table name a x y) :
    DSL.Equations [.debit (.relation name x y) n] a (assigned a name x y (table name a x y - n)) := by
  intro k
  by_cases h : k = .relation name x y
  · subst k
    simp [DSL.equation,DSL.Update.target,DSL.Equation.holds,assigned,table] at enough ⊢
    omega
  simp [DSL.equation,DSL.Update.target,DSL.Equation.holds,assigned,h,Ne.symm h]

private theorem preserved (a : DSL.State) :
    changed (table name a) (table name (assigned a name x y n)) x y := by
  intro r s _ _ neq
  simp [table,assigned,neq]

theorem full (ok : Sound d l name cap s) (u : Addr x) (v : Addr y) (width : n < modulus)
    (blocked : store cap s.current x y n = none) :
    Required cap name s (assigned (decode l name s) name x y n) := by
  have eq : table name (assigned (decode l name s) name x y n) x y = n := by simp [table,assigned]
  have fail := (store_refines ok.registry u v (preserved (name := name) (x := x) (y := y) (n := n) _)
    (by rw [eq]; exact width)).1.mp (by rw [eq]; exact blocked)
  refine ⟨x,y,u,v,fail,?_⟩
  rintro (free|cover)
  · exact (Nat.ne_of_lt free) fail.1
  exact cover x y u v fail.2.2 fail.2.1

private theorem validStorage (ok : Sound d l name cap s) (width : n < modulus)
    (done : store cap s.current x y n = some t.current) : t.Valid := by
  have prior := ok.ordinary.1
  have bound : s.current top + 1 < modulus := by
    have := ok.registry.size
    have := ok.registry.allowed
    unfold capacity modulus at *
    omega
  intro k lt
  have old := prior k lt
  unfold store at done
  split at done
  · split at done
    · contradiction
    rw [←Option.some.inj done]
    simp only [write,put,extend]
    repeat' first | assumption | split
  · rw [←Option.some.inj done]
    simp only [write,put]
    split <;> assumption

theorem below {k : Nat} (ok : Sound d l name cap s) (u : Addr x) (v : Addr y) (width : n < modulus)
    (done : store cap s.current x y n = some t.current) (small : k < index 0) :
    t.current k = s.current k := by
  have eq : table name (assigned (decode l name s) name x y n) x y = n := by simp [table,assigned]
  have next := (store_refines ok.registry u v (preserved (name := name) (x := x) (y := y) (n := n) _)
    (by rw [eq]; exact width)).2 t.current (by rw [eq]; exact done)
  have sizes := range _ u v (Nat.le_trans (next.bound y v) (Nat.le_trans next.size next.allowed))
  apply Classical.byContradiction
  intro ne
  rcases store_frame v done k ne with same | ⟨_,_,same⟩ <;> unfold index at * <;> omega

theorem stored (ok : Sound d l name cap s) (u : Addr x) (v : Addr y) (width : n < modulus)
    (done : store cap s.current x y n = some t.current)
    (low : state l t = state l s)
    (inv : d.invariant (assigned (decode l name s) name x y n)) :
    decode l name t = assigned (decode l name s) name x y n ∧
    Sound d l name cap t ∧ Writes cap name s t (decode l name t) := by
  have eq : table name (assigned (decode l name s) name x y n) x y = n := by simp [table,assigned]
  have next := (store_refines ok.registry u v (preserved (name := name) (x := x) (y := y) (n := n) _)
    (by rw [eq]; exact width)).2 t.current (by rw [eq]; exact done)
  have result : decode l name t = assigned (decode l name s) name x y n := by
    funext k
    cases k with
    | scalar _ | field _ _ => simp [decode,assigned,low]
    | relation k a b =>
      by_cases h : k = name ∧ Addr a ∧ Addr b
      · obtain ⟨rfl,ha,hb⟩ := h
        exact (ite_eq_left (show k = k ∧ Addr a ∧ Addr b from ⟨rfl,ha,hb⟩)).trans (next.exact a b ha hb)
      have ne : ¬(k = name ∧ a = x ∧ b = y) := by
        rintro ⟨rfl,rfl,rfl⟩
        exact h ⟨rfl,u,v⟩
      simp [decode,assigned,h,ne]
  refine ⟨result,⟨⟨validStorage ok width done,by rw [low]; exact ok.ordinary.2⟩,
      by rw [result]; exact inv,by rw [result]; exact next⟩,.inr ⟨x,y,u,v,?_⟩⟩
  rw [result]
  exact ⟨by rw [eq]; exact done,by rw [eq]; exact store_frame v done⟩

end Hence.IR.Auto.Relation
