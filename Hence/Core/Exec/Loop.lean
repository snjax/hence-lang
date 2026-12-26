import Hence.Core.Exec.Sound

/-! Heads of loops. At a head every place that a round changes gets a fresh
variable, and the invariant becomes a fact. A path that comes back to the head
owes the invariant and a smaller measure. -/
namespace Hence.Core.Exec
open EVM World World.Execution

/-! ### Overwriting blocks of a list -/
section
variable {α β : Type}

/-- Blocks at given offsets, written one after another. -/
def over : List α → List (Nat × List α) → List α
  | m, [] => m
  | m, (off,d) :: r => over (m.take off ++ d ++ m.drop (off+d.length)) r

def Fits (n : Nat) (bs : List (Nat × List α)) : Prop := ∀ b ∈ bs, b.1 + b.2.length ≤ n

def hit : List (Nat × List α) → Nat → Option α
  | [], _ => none
  | (off,d) :: r, i => (hit r i).or (if off ≤ i then d[i-off]? else none)

theorem over_get {m : List α} {bs : List (Nat × List α)} (fits : Fits m.length bs) (i : Nat) :
    (over m bs)[i]? = (hit bs i).or m[i]? := by
  induction bs generalizing m with
  | nil => simp [over,hit]
  | cons b bs ih =>
    obtain ⟨off,d⟩ := b
    have here : off + d.length ≤ m.length := fits (off,d) List.mem_cons_self
    have len : (m.take off ++ d ++ m.drop (off+d.length)).length = m.length := by
      simp only [List.length_append,List.length_take,List.length_drop]; omega
    rw [over,ih (by rw [len]; exact fun b h => fits b (List.mem_cons_of_mem _ h)),hit,Option.or_assoc]
    congr 1
    simp only [List.getElem?_append,List.length_append,List.length_take,List.getElem?_take,List.getElem?_drop]
    by_cases a : i < off
    · rw [ite_eq_left (by omega),ite_eq_left (by omega),ite_eq_left a,ite_eq_right (by omega)]; rfl
    by_cases c : i < off + d.length
    · rw [ite_eq_left (by omega),ite_eq_right (by omega),ite_eq_left (by omega),
        show i - min off m.length = i - off by omega,List.getElem?_eq_getElem (by omega)]; rfl
    · rw [ite_eq_right (by omega),ite_eq_left (by omega),List.getElem?_eq_none (l := d) (by omega),
        show off + d.length + (i - (min off m.length + d.length)) = i by omega]; rfl

theorem hit_shape {a b : List (Nat × List α)}
    (same : a.map (fun x => (x.1,x.2.length)) = b.map (fun x => (x.1,x.2.length))) (i : Nat) :
    (hit a i).isSome = (hit b i).isSome := by
  induction a generalizing b with
  | nil => cases b with | nil => rfl | cons => contradiction
  | cons x xs ih =>
    cases b with
    | nil => contradiction
    | cons y ys =>
      simp only [List.map_cons,List.cons.injEq,Prod.mk.injEq] at same
      obtain ⟨⟨o,l⟩,rest⟩ := same
      simp only [hit,Option.isSome_or,ih rest,o]
      congr 1
      split
      · rw [Bool.eq_iff_iff]; simp only [Option.isSome_iff_ne_none,ne_eq,List.getElem?_eq_none_iff,l]
      · rfl

theorem over_over {m : List α} {a b : List (Nat × List α)} (fa : Fits m.length a) (fb : Fits m.length b)
    (same : a.map (fun x => (x.1,x.2.length)) = b.map (fun x => (x.1,x.2.length))) :
    over (over m a) b = over m b := by
  have len : (over m a).length = m.length := by
    clear fb same
    induction a generalizing m with
    | nil => rfl
    | cons x xs ih =>
      have here := fa x List.mem_cons_self
      have l : (m.take x.1 ++ x.2 ++ m.drop (x.1+x.2.length)).length = m.length := by
        simp only [List.length_append,List.length_take,List.length_drop]; omega
      exact (ih (by rw [l]; exact fun b h => fa b (List.mem_cons_of_mem _ h))).trans l
  apply List.ext_getElem?
  intro i
  rw [over_get (by rw [len]; exact fb),over_get fa,over_get fb]
  have := hit_shape same i
  cases x : hit b i with
  | some => rfl
  | none =>
    rw [x] at this
    rw [Option.isSome_eq_false_iff.mp this |> Option.isNone_iff_eq_none.mp]; rfl

theorem over_same {m : List α} {bs : List (Nat × List α)} (fits : Fits m.length bs)
    (own : ∀ b ∈ bs, b.2 = (m.drop b.1).take b.2.length) : over m bs = m := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    have e : m.take b.1 ++ b.2 ++ m.drop (b.1+b.2.length) = m := by
      rw [own b List.mem_cons_self]
      have := fits b List.mem_cons_self
      rw [List.length_take,List.length_drop,Nat.min_eq_left (by omega),List.append_assoc,← List.drop_drop,
        List.take_append_drop,List.take_append_drop]
    change over (m.take b.1 ++ b.2 ++ m.drop (b.1+b.2.length)) bs = m
    rw [e]
    exact ih (fun x h => fits x (List.mem_cons_of_mem _ h)) fun x h => own x (List.mem_cons_of_mem _ h)

theorem over_map (f : α → β) (m : List α) (bs : List (Nat × List α)) :
    (over m bs).map f = over (m.map f) (bs.map fun b => (b.1,b.2.map f)) := by
  induction bs generalizing m with
  | nil => rfl
  | cons b bs ih =>
    simp only [over,List.map_cons]
    rw [ih]
    simp [List.map_append,List.map_take,List.map_drop]

/-- What the two arrivals have in common: only the blocks differ. -/
theorem over_back {m n : List α} {a b : List (Nat × List α)} (fm : Fits m.length a) (fn : Fits n.length a)
    (same : a.map (fun x => (x.1,x.2.length)) = b.map (fun x => (x.1,x.2.length)))
    (own : ∀ x ∈ b, x.2 = (m.drop x.1).take x.2.length) (meet : over m a = over n a) : over n b = m := by
  have fit {k : Nat} (h : Fits k a) : Fits k b := by
    intro x hx
    have : (x.1,x.2.length) ∈ a.map (fun x => (x.1,x.2.length)) := same ▸ List.mem_map_of_mem hx
    obtain ⟨y,hy,e⟩ := List.mem_map.mp this
    have := h y hy
    simp only [Prod.mk.injEq] at e
    omega
  rw [← over_over fn (fit fn) same,← meet,over_over fm (fit fm) same]
  exact over_same (fit fm) own

end

/-! ### Fresh variables at a head -/

def stackPart : Nat → List Site → List (Nat × Nat)
  | _, [] => []
  | b, .stack i :: r => (i,b) :: stackPart (b+1) r
  | b, _ :: r => stackPart (b+1) r

def memoryPart : Nat → List Site → List (Nat × Nat)
  | _, [] => []
  | b, .memory o :: r => (o,b) :: memoryPart (b+1) r
  | b, _ :: r => memoryPart (b+1) r

/-- Stack and memory with the variables from `b` on at the places of a head.
The memory must have its full size before. -/
def Sym.clear (vars : List Site) (b : Nat) (s : Sym) : Option (List W × Mem) :=
  if s.flat && (stackPart b vars).all (·.1 < s.stack.length) && (memoryPart b vars).all (·.1+32 ≤ s.mem.size) then
    some (over s.stack ((stackPart b vars).map fun (i,v) => (i,[.var v])),
      (memoryPart b vars).foldl (fun m (o,v) => m.put o [⟨.word (.var v),0,32⟩]) s.mem)
  else none

/-- The word at a place. -/
def look (b : Nat) (stack : List W) (mem : Mem) : Site → Option W
  | .stack i => stack[i]?
  | .memory o => if o+32 ≤ mem.size then (mem.slice o 32).toWord else none
  | .word w => if w.within b then some w else none
  | _ => none

def looks (b : Nat) (stack : List W) (mem : Mem) (ps : List Site) : Option (List W) := ps.mapM (look b stack mem)

/-- What the machine has at a place. -/
def Site.now (p : Process) : Site → Nat
  | .stack i => p.cpu.stack[i]?.getD 0
  | .memory o => read 32 (EVM.slice p.cpu.memory o 32)
  | _ => 0

/-- The variables of a head take their values from the machine. -/
def Val.land (ρ : Val) (b : Nat) (vars : List Site) (p : Process) : Val :=
  {ρ with var := fun i => if b ≤ i then match vars[i-b]? with
    | some x => x.now p
    | none => 0
    else ρ.var i}

theorem Val.land_agree (ρ : Val) {b : Nat} (pos : 0 < b) (vars : List Site) (p : Process) :
    Agree b ρ (ρ.land b vars p) :=
  ⟨pos,rfl,rfl,fun _ _ => rfl,fun _ lt => ite_eq_right (by omega),fun _ _ => rfl,fun _ _ => rfl,rfl⟩

theorem Val.WF.land [H : Hash] {ρ : Val} (h : ρ.WF) (b : Nat) (vars : List Site) (p : Process)
    (small : ∀ x ∈ p.cpu.stack, x < modulus) : (ρ.land b vars p).WF := by
  refine ⟨h.gas,h.value,h.funds,fun b => ?_,h.short,h.heard,fun i => ?_,h.store,h.tstore,h.rich⟩
  · have := h.size b
    cases b <;> exact this
  · change (if b ≤ i then _ else _) < _
    split
    · split
      · next x _ =>
        cases x with
        | stack i =>
          change p.cpu.stack[i]?.getD 0 < _
          cases e : p.cpu.stack[i]? with
          | none => exact Nat.two_pow_pos 256
          | some x => exact small x (List.mem_of_getElem? e)
        | memory => exact read_lt 32 _
        | word | oldStack | oldMemory | oldStore | oldField => exact Nat.two_pow_pos 256
      · exact Nat.two_pow_pos 256
    · exact h.var i

section
variable [H : Hash] {ρ : Val} {p : Process} {s t : Sym} {b : Nat} {vars : List Site}

theorem stackPart_var {i v : Nat} (h : (i,v) ∈ stackPart b vars) : ∃ j, v = b+j ∧ vars[j]? = some (.stack i) := by
  induction vars generalizing b with
  | nil => cases h
  | cons x xs ih =>
    have later (h : (i,v) ∈ stackPart (b+1) xs) : ∃ j, v = b+j ∧ (x :: xs)[j]? = some (.stack i) := by
      obtain ⟨j,rfl,e⟩ := ih h
      exact ⟨j+1,by omega,e⟩
    cases x with
    | stack k =>
      rcases List.mem_cons.mp h with e | h
      · cases e; exact ⟨0,rfl,rfl⟩
      · exact later h
    | memory | word | oldStack | oldMemory | oldStore | oldField => exact later h

theorem memoryPart_var {i v : Nat} (h : (i,v) ∈ memoryPart b vars) : ∃ j, v = b+j ∧ vars[j]? = some (.memory i) := by
  induction vars generalizing b with
  | nil => cases h
  | cons x xs ih =>
    have later (h : (i,v) ∈ memoryPart (b+1) xs) : ∃ j, v = b+j ∧ (x :: xs)[j]? = some (.memory i) := by
      obtain ⟨j,rfl,e⟩ := ih h
      exact ⟨j+1,by omega,e⟩
    cases x with
    | memory k =>
      rcases List.mem_cons.mp h with e | h
      · cases e; exact ⟨0,rfl,rfl⟩
      · exact later h
    | stack | word | oldStack | oldMemory | oldStore | oldField => exact later h

theorem Val.land_var {j : Nat} {x : Site} (h : vars[j]? = some x) : (ρ.land b vars p).var (b+j) = x.now p := by
  change (if b ≤ b+j then _ else _) = _
  rw [ite_eq_left (by omega),show b+j-b = j by omega,h]

theorem clear_some {x : List W × Mem} (h : s.clear vars b = some x) :
    (∀ i v, (i,v) ∈ stackPart b vars → i < s.stack.length) ∧ (∀ o v, (o,v) ∈ memoryPart b vars → o+32 ≤ s.mem.size) ∧
    x.1 = over s.stack ((stackPart b vars).map fun (i,v) => (i,[.var v])) ∧
    x.2 = (memoryPart b vars).foldl (fun m (o,v) => m.put o [⟨.word (.var v),0,32⟩]) s.mem ∧ s.flat = true := by
  unfold Sym.clear at h
  split at h <;> cases h
  next ok =>
  simp only [Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at ok
  exact ⟨fun i v m => ok.1.2 _ m,fun o v m => ok.2 _ m,rfl,rfl,ok.1.1⟩

theorem puts_den (m : Mem) (ms : List (Nat × Nat)) (fits : ∀ o v, (o,v) ∈ ms → o+32 ≤ m.size) :
    (ms.foldl (fun m (o,v) => m.put o [⟨.word (.var v),0,32⟩]) m).den ρ =
      over (m.den ρ) (ms.map fun (o,v) => (o,write 32 (ρ.var v))) := by
  induction ms generalizing m with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨o,v⟩ := x
    have here := fits o v List.mem_cons_self
    have word : Mem.den ρ [⟨.word (.var v),0,32⟩] = write 32 (ρ.var v) := by
      have : write 32 (ρ.var v) = EVM.slice (write 32 (ρ.var v)) 0 (write 32 (ρ.var v)).length := (slice_all _).symm
      rw [write_length] at this
      rw [this]
      simp only [Mem.den,List.flatMap_cons,List.flatMap_nil,List.append_nil,Chunk.den,Src.den,W.den]
    have one : (m.put o [⟨.word (.var v),0,32⟩]).den ρ =
        (m.den ρ).take o ++ write 32 (ρ.var v) ++ (m.den ρ).drop (o+(write 32 (ρ.var v)).length) := by
      rw [Mem.put_den,word]
      unfold EVM.put
      have ne : (write 32 (ρ.var v)).isEmpty = false := by
        cases e : write 32 (ρ.var v) with
        | nil => have := write_length 32 (ρ.var v); rw [e] at this; contradiction
        | cons => rfl
      rw [ne]
      simp only [Bool.false_eq_true,↓reduceIte]
      rw [slice_pad,List.drop_zero,show o - ((m.den ρ).length - 0) = 0 by rw [Mem.den_length]; omega,
        List.replicate_zero,List.append_nil]
    have size : (m.put o [⟨.word (.var v),0,32⟩]).size = m.size := by
      rw [← Mem.den_length ρ,one]
      simp only [List.length_append,List.length_take,List.length_drop,write_length,Mem.den_length]
      omega
    rw [List.foldl_cons,ih _ (fun o v h => by rw [size]; exact fits o v (List.mem_cons_of_mem _ h)),one]
    rfl

theorem clear_stack {x : List W × Mem} (at_ : At ρ t p) (scope : s.stack.all (W.within b) = true) (pos : 0 < b)
    (ct : t.clear vars b = some x) (cs : s.clear vars b = some x) :
    x.1.map (W.den (ρ.land b vars p)) = p.cpu.stack := by
  obtain ⟨ft,_,et,_⟩ := clear_some ct
  obtain ⟨fs,_,es,_⟩ := clear_some cs
  have len : p.cpu.stack.length = t.stack.length := by rw [at_.stack,List.length_map]
  rw [es,over_map,(ρ.land_agree pos vars p).words scope]
  refine over_back (m := p.cpu.stack) (a := (stackPart b vars).map fun (i,v) => (i,[ρ.var v])) ?_ ?_ ?_ ?_ ?_
  · intro y hy
    obtain ⟨⟨i,v⟩,m,rfl⟩ := List.mem_map.mp hy
    have := ft i v m
    simp only [List.length_singleton]; omega
  · intro y hy
    obtain ⟨⟨i,v⟩,m,rfl⟩ := List.mem_map.mp hy
    have := fs i v m
    simp only [List.length_singleton,List.length_map]; omega
  · simp only [List.map_map]; rfl
  · intro y hy
    simp only [List.map_map] at hy
    obtain ⟨⟨i,v⟩,m,rfl⟩ := List.mem_map.mp hy
    obtain ⟨j,rfl,at'⟩ := stackPart_var m
    have lt := ft i _ m
    change [(ρ.land b vars p).var (b+j)] = (p.cpu.stack.drop i).take 1
    rw [Val.land_var at',List.take_one,List.head?_drop]
    change [p.cpu.stack[i]?.getD 0] = _
    rw [List.getElem?_eq_getElem (by omega)]; rfl
  · have a := congrArg (List.map (W.den ρ)) (et.symm.trans es)
    rw [over_map,over_map,← at_.stack] at a
    simp only [List.map_map] at a
    exact a

theorem clear_memory {x : List W × Mem} (at_ : At ρ t p) (scope : s.mem.within b = true) (pos : 0 < b)
    (ct : t.clear vars b = some x) (cs : s.clear vars b = some x) :
    x.2.den (ρ.land b vars p) = p.cpu.memory := by
  obtain ⟨_,ft,_,et,flat⟩ := clear_some ct
  obtain ⟨_,fs,_,es,_⟩ := clear_some cs
  have len : p.cpu.memory.length = t.mem.size := by rw [at_.flat_mem flat,Mem.den_length]
  rw [es,puts_den _ _ fs,(ρ.land_agree pos vars p).mem scope]
  refine over_back (m := p.cpu.memory) (a := (memoryPart b vars).map fun (i,v) => (i,write 32 (ρ.var v))) ?_ ?_ ?_ ?_ ?_
  · intro y hy
    obtain ⟨⟨i,v⟩,m,rfl⟩ := List.mem_map.mp hy
    have := ft i v m
    simp only [write_length]; omega
  · intro y hy
    obtain ⟨⟨i,v⟩,m,rfl⟩ := List.mem_map.mp hy
    have := fs i v m
    simp only [write_length,Mem.den_length]; omega
  · simp only [List.map_map,Function.comp_def,write_length]
  · intro y hy
    obtain ⟨⟨i,v⟩,m,rfl⟩ := List.mem_map.mp hy
    obtain ⟨j,rfl,at'⟩ := memoryPart_var m
    have lt := ft i _ m
    change write 32 ((ρ.land b vars p).var (b+j)) = (p.cpu.memory.drop i).take (write 32 _).length
    rw [Val.land_var at',write_length]
    change write 32 (read 32 (EVM.slice p.cpu.memory i 32)) = _
    rw [write_read _ _ (slice_length _ _ _),slice_pad,show 32 - (p.cpu.memory.length - i) = 0 by omega,
      List.replicate_zero,List.append_nil]
  · have a := congrArg (Mem.den ρ) (et.symm.trans es)
    rw [puts_den _ _ ft,puts_den _ _ fs,← at_.flat_mem flat] at a
    exact a

/-- The word that a look finds. -/
theorem looks_same {σ : Val} (wf : ρ.WF) (wf' : σ.WF) (ag : Agree b ρ σ) {a c : List W} {m n : Mem}
    (stack : a.map (W.den ρ) = c.map (W.den σ)) (memory : m.den ρ = n.den σ) {ps : List Site} {xs ys : List W}
    (hx : looks b a m ps = some xs) (hy : looks b c n ps = some ys) :
    xs.map (W.den ρ) = ys.map (W.den σ) := by
  have one {q : Site} {x y : W} (hx : look b a m q = some x) (hy : look b c n q = some y) : x.den ρ = y.den σ := by
    cases q with
    | stack i =>
      have := congrArg (·[i]?) stack
      simp only [List.getElem?_map] at this
      simp only [look] at hx hy
      rw [hx,hy] at this
      exact Option.some.inj this
    | memory o =>
      simp only [look] at hx hy
      split at hx <;> try contradiction
      split at hy <;> try contradiction
      rw [← Mem.toWord_read wf hx,← Mem.toWord_read wf' hy,Mem.slice_den,Mem.slice_den,memory]
    | word w =>
      simp only [look] at hx hy
      split at hx <;> try contradiction
      next ok =>
      rw [ite_eq_left ok] at hy
      cases hx; cases hy
      exact (ag.den ok).symm
    | oldStack | oldMemory | oldStore | oldField => simp only [look] at hx; contradiction
  induction ps generalizing xs ys with
  | nil => cases hx; cases hy; rfl
  | cons q ps ih =>
    simp only [looks,List.mapM_cons,Option.pure_def,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.some.injEq] at hx hy ih
    obtain ⟨x,hx,xs,hxs,rfl⟩ := hx
    obtain ⟨y,hy,ys,hys,rfl⟩ := hy
    rw [List.map_cons,List.map_cons,one hx hy,ih hxs hys]

/-- Everything but stack, memory, path and price. -/
def Sym.alike (t s : Sym) : Bool :=
  decide (t.pc = s.pc) && decide (t.ret = s.ret) && decide (t.writes = s.writes) && decide (t.twrites = s.twrites) &&
  decide (t.logs = s.logs) && decide (t.epoch = s.epoch) && decide (t.outer = s.outer) && decide (t.sent = s.sent) &&
  s.warm.all (· ∈ t.warm) && decide (t.aids = s.aids)

/-- The machine at a head, seen with fresh variables. `s` is the state of the
first arrival and `t` that of the present one. -/
theorem At.land {x : List W × Mem} {u : Sym} (at_ : At ρ t p) (scope : s.within b = true) (pos : 0 < b)
    (ct : t.clear vars b = some x) (cs : s.clear vars b = some x) (same : t.alike s = true)
    (asks : ∀ a ∈ s.asks, a.bytes ρ ∈ ρ.asked)
    (hu : u = {s with stack := x.1, mem := x.2, vars := u.vars, path := u.path, cost := u.cost, need := u.need, fuel := u.fuel}) :
    At (ρ.land b vars p) u p := by
  simp only [Sym.alike,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at same
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨pc,ret⟩,ws⟩,ts⟩,ls⟩,ep⟩,out⟩,cs'⟩,warm⟩,_⟩ := same
  have ag := ρ.land_agree pos vars p
  have all := scope
  simp only [Sym.within,Bool.and_eq_true] at all
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨st,mm⟩,_⟩,_⟩,_⟩,_⟩,_⟩,rt⟩,_⟩,_⟩,_⟩,_⟩ := all
  have links : Links ρ s p.journal := by
    obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13⟩ := at_.links
    exact ⟨by rw [← out]; exact h1,h2,h3,h4,by rw [← out]; exact h5,by rw [← out]; exact h6,by rw [← out]; exact h7,
      by rw [← ws,← ep]; exact h8,by rw [← ts,← ep]; exact h9,by rw [← ls,← out]; exact h10,
      fun k m => h11 k (warm k m),asks,by rw [← cs']; exact h13⟩
  have stack := clear_stack at_ st.2 pos ct cs
  have memory := clear_memory at_ mm pos ct cs
  have links := (ag.links scope links).same (t := u) (by rw [hu]) (by rw [hu]) (by rw [hu]) (by rw [hu]) (by rw [hu])
    (by rw [hu]) (by rw [hu]) (by rw [hu])
  refine ⟨at_.env,by rw [hu]; exact at_.pc.trans pc,by rw [hu]; exact stack.symm,?_,?_,links⟩
  · rw [hu]
    have ⟨a,b⟩ := Sym.flat_eq (clear_some cs).2.2.2.2
    dsimp only; rw [a,b]; exact Lay.of memory.symm
  rw [at_.ret]
  have : u.ret = s.ret := by rw [hu]
  unfold Sym.returned
  rw [this,ret]
  split
  · rfl
  · rfl

end

/-! ### Arrivals -/

structure Leaf where
  state : Sym
  kind : Kind
  data : Out
  /-- Such a path ends at the head of a loop, or at a call that leaves methods open,
  and not with the frame. -/
  owed : Option Owed := none
  deriving Repr, DecidableEq

/-- A loop that a path has entered. `from_` is the state of the first arrival
and `head` that of any arrival. If it `waits`, then the paths are still on the
way from the branch to the head. Then `from_` is what they have in common. -/
structure Loop where
  cut : Cut
  from_ : Sym
  head : Sym
  args : List W
  waits : Bool := false
  deriving Repr

/-- All rounds are paid for in advance. -/
def Sym.enter (s : Sym) (c : Cut) (x : List W × Mem) (args : List W) : Sym :=
  {s with
    stack := x.1, mem := x.2, path := .law c.law args :: s.path, vars := s.vars + c.vars.length
    cost := s.cost + c.bound*c.price, need := max s.need (s.cost + c.bound*c.price), fuel := none}

def Sym.arrive (c : Cut) (s : Sym) : Except String (Loop × Leaf) :=
  match s.clear c.vars s.vars with
  | none => .error s!"pc {s.pc}: the loop changes a word that does not exist before it"
  | some x =>
    match looks s.vars s.stack s.mem c.args, looks s.vars x.1 x.2 c.args with
    | some now, some args =>
      let u := s.enter c x args
      if s.within s.vars ∧ u.within u.vars then
        .ok (⟨c,s,u,args,false⟩,⟨{s with cost := u.cost, need := u.need},.fault,.parts [],some (.start c now)⟩)
      else .error s!"pc {s.pc}: scope of a loop"
    | _, _ => .error s!"pc {s.pc}: the invariant names a word that is not there"

/-- Zeros at the places that the paths may leave different. -/
def Mem.blank (vars : List Site) (m : Mem) : Mem :=
  (memoryPart 0 vars).foldl (fun m (o,_) => m.put o [⟨.word (.lit 0),0,32⟩]) m

/-- The words of a law that stood at the branch. -/
def Sym.recall (s : Sym) : Site → Site
  | .oldStack i => match s.stack[i]? with | some w => .word w | none => .oldStack i
  | .oldMemory o => match if o+32 ≤ s.mem.size then (s.mem.slice o 32).toWord else none with
    | some w => .word w
    | none => .oldMemory o
  | .oldStore k => .word (s.writes.load s.path (.sel s.epoch) k)
  -- cut out of the word as the code does it: such terms are replaced by the entries of the tables
  | .oldField k shift bits =>
    let w := s.writes.load s.path (.sel s.epoch) k
    let w := if shift = 0 then w else .bin .shr (.lit shift) w
    .word (if shift+bits < 256 then .bin .and w (.lit (2^bits-1)) else w)
  | x => x

/-- `t` is one arrival, found by a search that nobody has to trust. The common state keeps from it
only where the words stand. What is known are the facts from before the branch. -/
def Sym.meeting (s t : Sym) (k : Cut) : Except String Loop :=
  let c := {k with args := k.args.map s.recall}
  match ({s with
      pc := t.pc, ret := t.ret, fuel := none
      stack := over t.stack ((stackPart 0 c.vars).map fun (i,_) => (i,[.lit 0])), mem := t.mem.blank c.vars
      cost := s.cost+c.arms, need := max s.need (s.cost+c.arms)} : Sym).arrive c with
  | .ok (h,_) => .ok {h with waits := true}
  | .error e => .error e

/-- The same loop, seen from the same place of the program. A function can have
a loop and be called twice, then the return address differs. -/
def Loop.similar (h : Loop) (t : Sym) : Bool :=
  h.cut.pc = t.pc && t.stack.length = h.from_.stack.length &&
  (t.stack.zip h.head.stack).all fun (a,b) => match a.num?, b.num? with
    | some x, some y => x = y
    | _, _ => true

/-- What keeps a round from being one. -/
def Loop.differs (h : Loop) (t : Sym) (x : List W × Mem) : String :=
  let places := (List.range x.1.length).filter fun i => x.1[i]? != h.head.stack[i]?
  if !places.isEmpty then s!"the loop changes the stack at {places}, which its annotation does not say" else
  if x.2.size != h.head.mem.size then "the memory grows in the loop" else
  if x.2 != h.head.mem then "the loop changes memory that its annotation does not name" else
  if t.writes != h.from_.writes || t.twrites != h.from_.twrites then "the loop writes storage" else
  if t.logs != h.from_.logs then "the loop emits events" else
  if t.sent != h.from_.sent || t.aids != h.from_.aids || t.ret != h.from_.ret then "the loop makes calls" else
  if t.asks.any (· ∉ h.from_.asks) then "the loop hashes" else
  if t.cost > h.head.cost + h.cut.price || t.need > max h.head.need (h.head.cost + h.cut.price) then
    s!"a round costs {max (t.cost - h.head.cost) (t.need - h.head.cost)}, but {h.cut.price} is claimed" else
  "a round ends in another state"

/-- What keeps two paths from going on as one. -/
def Loop.parts (h : Loop) (t : Sym) (x : List W × Mem) : String :=
  if t.cost > h.from_.cost || t.need > h.head.need then
    s!"this one costs {max t.cost t.need - (h.from_.cost - h.cut.arms)}, but {h.cut.arms} is claimed" else
  if x.1 != h.head.stack then
    s!"at {(List.range x.1.length).filter fun i => x.1[i]? != h.head.stack[i]?} on the stack" else
  if x.2 != h.head.mem then "in memory" else "in what they have done"

/-- The gas of a round is part of the price that was paid at the first arrival. -/
def Loop.close (h : Loop) (t : Sym) : Except String Leaf :=
  match t.clear h.cut.vars h.from_.vars, looks h.from_.vars t.stack t.mem h.cut.args with
  | some x, some now =>
    if x = (h.head.stack,h.head.mem) ∧ t.alike h.from_ ∧ t.asks.all (· ∈ h.from_.asks) ∧
        t.cost ≤ h.head.cost + h.cut.price ∧ t.need ≤ max h.head.need (h.head.cost + h.cut.price) then
      .ok ⟨{t with cost := 0, need := 0},.fault,.parts [],
        some (.round h.cut now h.args (max (t.cost - h.head.cost) (if t.need ≤ h.head.need then 0 else t.need - h.head.cost)))⟩
    else .error s!"pc {t.pc}: {h.differs t x}"
  | _, _ => .error s!"pc {t.pc}: a word of the loop is missing after a round"

/-- A path from the branch has come to the head. It owes what a first arrival owes. -/
def Loop.meet (h : Loop) (t : Sym) : Except String Leaf :=
  match t.clear h.cut.vars h.from_.vars, looks h.from_.vars t.stack t.mem h.cut.args with
  | some x, some now =>
    if x = (h.head.stack,h.head.mem) ∧ t.alike h.from_ ∧ t.cost ≤ h.from_.cost ∧ t.need ≤ h.head.need then
      .ok ⟨{t with cost := h.head.cost, need := h.head.need},.fault,.parts [],some (.start h.cut now)⟩
    else .error s!"pc {t.pc}: paths that shall go on as one differ, {h.parts t x}"
  | _, _ => .error s!"pc {t.pc}: a word is missing where paths meet"

def closes (t : Sym) : List Loop → Option (Except String Leaf)
  | [] => none
  | h :: hs => if h.similar t then some (if h.waits then h.meet t else h.close t) else closes t hs

/-- Whether `t` stands before a loop that this path has been through already, and not at the end of a round of it. The first
round of an outer loop can run through the inner one before the outer one begins, see `Code.headAt`. -/
def afresh (t : Sym) (hs : List Loop) : Bool :=
  (hs.filter (·.cut.pc = t.pc)).length = 1 && (hs.takeWhile (·.cut.pc ≠ t.pc)).any (0 < ·.cut.bound)

def returns (t : Sym) (hs : List Loop) : Option (Except String Leaf) :=
  match closes t hs with
  | some (.error e) => if afresh t hs then none else some (.error e)
  | r => r

/-- What a first arrival has checked. -/
structure Loop.Made (h : Loop) (l : Leaf) : Prop where
  clear : h.from_.clear h.cut.vars h.from_.vars = some (h.head.stack,h.head.mem)
  now : ∃ now, looks h.from_.vars h.from_.stack h.from_.mem h.cut.args = some now ∧
    l = ⟨{h.from_ with cost := h.head.cost, need := h.head.need},.fault,.parts [],some (.start h.cut now)⟩
  args : looks h.from_.vars h.head.stack h.head.mem h.cut.args = some h.args
  head : h.head = h.from_.enter h.cut (h.head.stack,h.head.mem) h.args
  before : h.from_.within h.from_.vars = true
  within : h.head.within h.head.vars = true

theorem arrive_made {c : Cut} {s : Sym} {h : Loop} {l : Leaf} (e : s.arrive c = .ok (h,l)) :
    h.from_ = s ∧ h.cut = c ∧ h.Made l := by
  unfold Sym.arrive at e
  split at e
  · contradiction
  next x cl =>
  split at e
  · next now args e1 e2 =>
    dsimp only at e
    split at e <;> cases e
    next ok => exact ⟨rfl,rfl,cl,⟨now,e1,rfl⟩,e2,rfl,ok.1,ok.2⟩
  · contradiction

structure Loop.Closed (h : Loop) (t : Sym) (l : Leaf) : Prop where
  clear : t.clear h.cut.vars h.from_.vars = some (h.head.stack,h.head.mem)
  now : ∃ now g, looks h.from_.vars t.stack t.mem h.cut.args = some now ∧
    l = ⟨{t with cost := 0, need := 0},.fault,.parts [],some (.round h.cut now h.args g)⟩
  alike : t.alike h.from_ = true
  asks : ∀ a ∈ t.asks, a ∈ h.from_.asks
  cost : t.cost ≤ h.head.cost + h.cut.price
  need : t.need ≤ max h.head.need (h.head.cost + h.cut.price)

theorem close_closed {h : Loop} {t : Sym} {l : Leaf} (e : h.close t = .ok l) : h.Closed t l := by
  unfold Loop.close at e
  split at e
  · next x now cl lo =>
    split at e <;> cases e
    next ok =>
    obtain ⟨rfl,al,as,co,ne⟩ := ok
    exact ⟨cl,⟨now,_,lo,rfl⟩,al,fun a m => of_decide_eq_true (List.all_eq_true.mp as a m),co,ne⟩
  · contradiction

structure Loop.Met (h : Loop) (t : Sym) (l : Leaf) : Prop where
  clear : t.clear h.cut.vars h.from_.vars = some (h.head.stack,h.head.mem)
  now : ∃ now, looks h.from_.vars t.stack t.mem h.cut.args = some now ∧
    l = ⟨{t with cost := h.head.cost, need := h.head.need},.fault,.parts [],some (.start h.cut now)⟩
  alike : t.alike h.from_ = true
  cost : t.cost ≤ h.from_.cost
  need : t.need ≤ h.head.need

theorem meet_met {h : Loop} {t : Sym} {l : Leaf} (e : h.meet t = .ok l) : h.Met t l := by
  unfold Loop.meet at e
  split at e
  · next x now cl lo =>
    split at e <;> cases e
    next ok =>
    obtain ⟨rfl,al,co,ne⟩ := ok
    exact ⟨cl,⟨now,lo,rfl⟩,al,co,ne⟩
  · contradiction

theorem closes_some {t : Sym} {hs : List Loop} {l : Leaf} (e : closes t hs = some (.ok l)) :
    ∃ pre h outer, hs = pre ++ h :: outer ∧ (h.waits = false ∧ h.Closed t l ∨ h.waits = true ∧ h.Met t l) := by
  induction hs with
  | nil => contradiction
  | cons h hs ih =>
    unfold closes at e
    split at e
    · refine ⟨[],h,hs,rfl,?_⟩
      have e := Option.some.inj e
      split at e
      · next w => exact .inr ⟨w,meet_met e⟩
      · next w => exact .inl ⟨Bool.eq_false_iff.mpr w,close_closed e⟩
    · obtain ⟨pre,g,outer,rfl,ok⟩ := ih e
      exact ⟨h :: pre,g,outer,rfl,ok⟩

theorem returns_some {t : Sym} {hs : List Loop} {l : Leaf} (e : returns t hs = some (.ok l)) :
    ∃ pre h outer, hs = pre ++ h :: outer ∧ (h.waits = false ∧ h.Closed t l ∨ h.waits = true ∧ h.Met t l) := by
  unfold returns at e
  split at e
  · split at e <;> cases e
  · exact closes_some e

section
variable [H : Hash] {ρ σ : Val} {p : Process} {s t : Sym} {h : Loop} {l : Leaf} {hs : List Loop}

/-- The rounds that remain. -/
def Loop.rank (ρ : Val) (h : Loop) : Nat := h.cut.rank.den (h.args.map (W.den ρ))

/-- Gas of the rounds that were paid for and did not happen yet. -/
def slack (ρ : Val) : List Loop → Nat
  | [] => 0
  | h :: hs => (if h.waits then 0 else h.rank ρ * h.cut.price) + slack ρ hs

theorem slack_runs (runs : h.waits = false) : slack ρ (h :: hs) = h.rank ρ * h.cut.price + slack ρ hs := by
  change (if h.waits then 0 else _) + _ = _
  rw [runs]; rfl

theorem slack_waits (waits : h.waits = true) : slack ρ (h :: hs) = slack ρ hs := by
  change (if h.waits then 0 else _) + _ = _
  rw [waits]; exact Nat.zero_add _

/-- The paths have come together, and the rounds can begin. -/
def Loop.begin (h : Loop) : Loop := {h with waits := false}

theorem Loop.Made.waiting (m : h.Made l) (b : Bool) : ({h with waits := b} : Loop).Made l :=
  ⟨m.clear,m.now,m.args,m.head,m.before,m.within⟩

theorem meeting_made {c : Cut} {s t : Sym} {h : Loop} (e : s.meeting t c = .ok h) :
    h.waits = true ∧ h.from_.path = s.path ∧ h.from_.vars = s.vars ∧ h.from_.asks = s.asks ∧
      s.need ≤ h.from_.need ∧ ∃ l, h.Made l := by
  unfold Sym.meeting at e
  dsimp only at e
  split at e <;> cases e
  next g l made =>
  obtain ⟨a,_,m⟩ := arrive_made made
  refine ⟨rfl,?_,?_,?_,?_,l,m.waiting true⟩ <;> dsimp only <;> rw [a]
  exact Nat.le_max_left _ _

theorem Agree.mono {m n : Nat} (h : Agree m ρ σ) (le : n ≤ m) (pos : 0 < n) : Agree n ρ σ :=
  ⟨pos,h.frame,h.asked,fun i lt => h.world i (by omega),fun i lt => h.var i (by omega),fun i lt => h.reply i (by omega),
    fun i lt => h.state i (by omega),h.left⟩

theorem Loop.Made.words (m : h.Made l) : h.args.all (W.within h.head.vars) = true := by
  have w := m.within
  simp only [Sym.within,Bool.and_eq_true] at w
  have := List.all_eq_true.mp w.1.1.1.1.1.2 (.law h.cut.law h.args) (by rw [m.head]; exact List.mem_cons_self)
  exact this

theorem Loop.Made.more (m : h.Made l) : h.from_.vars ≤ h.head.vars := by
  rw [m.head]; exact Nat.le_add_right _ _

theorem Loop.Made.cost (m : h.Made l) : h.head.cost ≤ h.head.need := by
  rw [m.head]; exact Nat.le_max_right _ _

/-- At a head the machine is where the head says, under the values that it has now. -/
theorem Loop.Made.land (m : h.Made l) (wf : ρ.WF) (at_ : At ρ t p) (pos : 0 < h.from_.vars)
    (cl : t.clear h.cut.vars h.from_.vars = some (h.head.stack,h.head.mem)) (same : t.alike h.from_ = true)
    {now : List W} (words : looks h.from_.vars t.stack t.mem h.cut.args = some now)
    (path : h.from_.holds ρ) (asks : ∀ a ∈ h.from_.asks, a.bytes ρ ∈ ρ.asked)
    (law : h.cut.law.holds (now.map (W.den ρ)) 0) :
    let σ := ρ.land h.from_.vars h.cut.vars p
    At σ h.head p ∧ σ.WF ∧ h.head.holds σ ∧ h.rank σ = h.cut.rank.den (now.map (W.den ρ)) := by
  dsimp only
  have ag := ρ.land_agree pos h.cut.vars p
  have wf' := wf.land h.from_.vars h.cut.vars p (by
    rw [at_.stack]
    intro x mem
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp mem
    exact W.den_lt wf w)
  have here := at_.land m.before pos cl m.clear same asks (u := h.head) (by
    have := m.head
    generalize h.head = u at this ⊢
    rw [this]; rfl)
  have flat : h.head.flat = true := by
    have := (clear_some m.clear).2.2.2.2
    rw [m.head]; exact this
  have e := looks_same wf wf' ag (a := t.stack) (c := h.head.stack) (m := t.mem) (n := h.head.mem)
    (at_.stack.symm.trans here.stack) ((at_.flat_mem (clear_some cl).2.2.2.2).symm.trans (here.flat_mem flat)) words m.args
  refine ⟨here,wf',?_,by unfold Loop.rank; rw [e]⟩
  intro f mem
  rw [m.head] at mem
  rcases List.mem_cons.mp mem with rfl | mem
  · change h.cut.law.holds _ 0
    rw [← e]; exact law
  · exact ag.holds m.before path f mem

theorem Sym.alike_self (s : Sym) : s.alike s = true := by
  simp [Sym.alike]

/-- What is known about the loops that a path has entered. -/
inductive Loops (c : Code) (run : List Loop → Sym → Prop) (K : Nat) (ρ : Val) : Nat → List Loop → Prop
  | nil {v : Nat} : Loops c run K ρ v []
  | wait {v : Nat} {h : Loop} {hs : List Loop} {l : Leaf} (waits : h.waits = true) (le : h.from_.vars ≤ v) (made : h.Made l)
      (again : run (h.begin :: hs) h.head) (path : h.from_.holds ρ)
      (asks : ∀ a ∈ h.from_.asks, a.bytes ρ ∈ ρ.asked) (pos : 0 < h.from_.vars)
      (rest : Loops c run K ρ h.from_.vars hs) : Loops c run K ρ v (h :: hs)
  | cons {v : Nat} {h : Loop} {hs : List Loop} {l : Leaf} (runs : h.waits = false) (le : h.head.vars ≤ v) (made : h.Made l)
      (again : run (h :: hs) h.head) (path : h.from_.holds ρ)
      (asks : ∀ a ∈ h.from_.asks, a.bytes ρ ∈ ρ.asked) (cheap : h.head.need ≤ K) (pos : 0 < h.from_.vars)
      (rest : Loops c run K ρ h.from_.vars hs) : Loops c run K ρ v (h :: hs)

variable {c : Code} {run : List Loop → Sym → Prop} {K : Nat}

theorem Loops.more {m n : Nat} (h : Loops c run K ρ m hs) (le : m ≤ n) : Loops c run K ρ n hs := by
  cases h with
  | nil => exact .nil
  | wait w a b c d e f g => exact .wait w (Nat.le_trans a le) b c d e f g
  | cons w a b c d e f g h => exact .cons w (Nat.le_trans a le) b c d e f g h

theorem Loops.agree {m : Nat} (ag : Agree m ρ σ) (h : Loops c run K ρ m hs) :
    Loops c run K σ m hs ∧ slack σ hs = slack ρ hs := by
  induction h with
  | nil => exact ⟨.nil,rfl⟩
  | @wait v h hs l waits le made again path asks pos rest ih =>
    have ag' := ag.mono le pos
    have ⟨rest',same⟩ := ih ag'
    refine ⟨.wait waits le made again (ag'.holds made.before path) (fun a mem => ?_) pos rest',?_⟩
    · have all := made.before
      simp only [Sym.within,Bool.and_eq_true] at all
      rw [ag'.bytes (List.all_eq_true.mp all.1.2 a mem),ag'.asked]; exact asks a mem
    · unfold slack
      rw [same,waits]; rfl
  | @cons v h hs l runs le made again path asks cheap pos rest ih =>
    have more := made.more
    have ag' := ag.mono (Nat.le_trans more le) pos
    have ⟨rest',same⟩ := ih ag'
    refine ⟨.cons runs le made again (ag'.holds made.before path) (fun a mem => ?_) cheap pos rest',?_⟩
    · have all := made.before
      simp only [Sym.within,Bool.and_eq_true] at all
      rw [ag'.bytes (List.all_eq_true.mp all.1.2 a mem),ag'.asked]; exact asks a mem
    · unfold slack Loop.rank
      rw [same,runs,(ag.mono le (Nat.lt_of_lt_of_le pos more)).words made.words]

theorem Loops.find {v : Nat} {pre outer : List Loop} (all : Loops c run K ρ v (pre ++ h :: outer)) :
    Loops c run K ρ v (h :: outer) ∧ slack ρ (h :: outer) ≤ slack ρ (pre ++ h :: outer) := by
  induction pre generalizing v with
  | nil => exact ⟨all,Nat.le_refl _⟩
  | cons g pre ih =>
    cases all with
    | wait _ le _ _ _ _ _ rest =>
      have ⟨a,b⟩ := ih rest
      exact ⟨a.more le,Nat.le_trans b (Nat.le_add_left _ _)⟩
    | cons _ le made _ _ _ _ _ rest =>
      have ⟨a,b⟩ := ih rest
      exact ⟨a.more (Nat.le_trans made.more le),Nat.le_trans b (Nat.le_add_left _ _)⟩

end

end Hence.Core.Exec
