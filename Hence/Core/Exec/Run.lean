import Hence.Core.Exec.Make
import Hence.Core.Exec.Loop
import Hence.Core.Sound.Steps

/-! The executor walks every path of the literal code and returns its leaves.
`exec_sound` is the only link to the machine: every real execution, at every
gas budget and for every hash, is described by one of the leaves. -/
namespace Hence.Core.Exec
open EVM World World.Execution

/-- The number of operations in a term, written out. -/
def W.weight : W → Nat
  | .un _ a | .hash a => a.weight+1
  | .bin _ a b | .cons a b => a.weight+b.weight+1
  | .mulmod a b c | .ite a b c => a.weight+b.weight+c.weight+1
  | .sel _ k | .tsel _ k | .fetch _ k | .codeSize _ k => k.weight+1
  | _ => 0

/-- Results that later code tends to use several times get a name. This keeps
terms small and gives the arithmetic goals one atom per nonlinear operation.
A long term gets one as well: code that uses its words twice, step after step,
would double it each time. -/
def W.heavy : W → Bool
  | .bin .mul .. | .bin .div .. | .bin .mod .. | .mulmod .. | .ite .. | .sel .. | .tsel .. => true
  | t => 24 ≤ t.weight

/-- The mask `m` of the lowest bits changes nothing on a word that has no others, such as an address that is masked again. -/
def W.idles (path : List Fact) (m : Nat) (a : W) : Bool :=
  m < modulus && m+1 == 2^(m+1).log2 && (a.range path 8).2 ≤ m

def W.unmask (path : List Fact) (t : W) : W :=
  match t with
  | .bin .and (.lit m) a | .bin .and a (.lit m) => if a.idles path m then a else t
  | _ => t

/-- `a` is a remainder of a division by `b`, which is not zero. -/
def W.remains (path : List Fact) (a b : W) : Bool :=
  match (match a with | .var i => (named path i).getD a | _ => a) with
  | .bin .mod _ d => d = b && 0 < (b.range path 8).1
  | _ => false

def W.rest (path : List Fact) : W → W
  | .bin .lt a b => if a.remains path b then .lit 1 else .bin .lt a b
  | .bin .gt b a => if a.remains path b then .lit 1 else .bin .gt b a
  | t => t

/-- An operation that changes nothing, such as the zero that a compiler adds to the slot of the first field. Without this rule
the same slot would have several names, and each would be paid for as a new one. Shifts by zero and an `or` with zero stay:
the rule for the bit length of a word reads its steps from them if the word is known to be small. -/
def W.neutral : W → W
  | .bin .add a (.lit 0) | .bin .add (.lit 0) a | .bin .sub a (.lit 0)
  | .bin .mul a (.lit 1) | .bin .mul (.lit 1) a | .bin .div a (.lit 1) => a
  | t => t

/-- `a` is a remainder of a division by `b`, which is not zero. -/
def W.remains (path : List Fact) (a b : W) : Bool :=
  match (match a with | .var i => (named path i).getD a | _ => a) with
  | .bin .mod _ d => d = b && 0 < (b.range path 8).1
  | _ => false

def W.rest (path : List Fact) : W → W
  | .bin .lt a b => if a.remains path b then .lit 1 else .bin .lt a b
  | .bin .gt b a => if a.remains path b then .lit 1 else .bin .gt b a
  | t => t

/-- A computed value that the path condition fixes, such as a known selector. A signed comparison of two words with
the same known sign becomes the usual one. -/
def W.resolve (path : List Fact) (t : W) : W :=
  match t with
  | .bin .slt a b | .bin .sgt b a =>
    match (a.range path 8).sign, (b.range path 8).sign with
    | some p, some q => if p = q then .mkBin .lt a b else .lit (if p then 1 else 0)
    | _, _ => t
  | .bin .. | .un .. | .mulmod .. => let t := (((t.cancel.jumpless path).unmask path).neutral).rest path; let r := t.range path 8; if r.1 = r.2 then .lit r.1 else t
  | _ => t

def Sym.settle (s : Sym) : Sym :=
  match s.stack with
  | t :: r => {s with stack := t.resolve s.path :: r}
  | [] => s

def Sym.label (s : Sym) : Sym :=
  match s.stack with
  | t :: r =>
    if t.heavy && s.within s.vars then
      {s with stack := .var s.vars :: r, path := .name s.vars t :: s.path, vars := s.vars+1}
    else s
  | [] => s

def Sym.tidy (s : Sym) : Sym := s.settle.label

/-- A computed word of the stack gets a name. -/
def Sym.nameAt (s : Sym) (i : Nat) : Sym :=
  match s.stack[i]? with
  | none | some (.lit _) | some (.var _) => s
  | some t =>
    if s.within s.vars then
      {s with stack := s.stack.set i (.var s.vars), path := .name s.vars t :: s.path, vars := s.vars+1}
    else s

/-- The arguments of a function get names where it begins. So its terms look the same for all callers. -/
def Sym.named (s : Sym) (is : List Nat) : Sym := is.foldl Sym.nameAt s

def Sym.charge (s : Sym) (cost guard : Nat) (t : Sym) : Sym :=
  {t with
    path := s.path, vars := s.vars
    cost := s.cost+cost, need := max s.need (s.cost+max cost guard)}

def Sym.assume (s : Sym) (f : Fact) : Sym := {s with path := f :: (f.parts s.path 256 ++ s.path)}

/-- A gas reading is an arbitrary word. -/
def Sym.reading (s : Sym) : Sym :=
  {s.step (.var s.vars :: s.stack) with
    vars := s.vars+1, cost := s.cost+2, need := max s.need (s.cost+2), fuel := some s.vars}

/-- The price of a call. What the other contract uses is counted apart. -/
def Sym.pay (s : Sym) (cost : Nat) (t : Sym) : Sym :=
  {t with cost := s.cost+cost, need := max s.need (s.cost+cost)}

/-- The price of a call with a guard, see `Move.aid`. -/
def Sym.lend (s : Sym) (cost guard : Nat) (t : Sym) : Sym :=
  {t with cost := s.cost+cost, need := max s.need (s.cost+guard)}

/-- The last call leaves methods open. -/
def Sym.opens (t : Sym) : Bool := match t.sent with | x :: _ => !x.during.isEmpty | [] => false

/-- The path up to a call that leaves methods open. -/
def Sym.offers (s : Sym) (cost : Nat) (t : Sym) : Leaf :=
  ⟨{s with sent := t.sent, cost := s.cost+cost, need := max s.need (s.cost+cost)},.fault,.parts [],some .window⟩

/-- The path up to the call of a library. -/
def Sym.begs (s : Sym) (law : Law) (args : List W) : Leaf := ⟨s,.fault,.parts [],some (.bounds s.pc law args)⟩

/-- Whether all places that a loop changes are there. Memory is longer once it has been written. -/
def Sym.reaches (s : Sym) (vars : List Site) : Bool := vars.all fun
  | .memory o => o+32 ≤ s.mem.size
  | _ => true

/-- The annotated place at which the path stands. A loop whose variables are not in memory yet, because its first round
writes them, begins at a later arrival. Until then its code is like any other. -/
def Code.headAt (c : Code) (s : Sym) : Option Cut := (c.cutAt s.pc).filter fun k => k.passed || s.reaches k.vars

/-- Some path that comes to `pc`. This is a search: nothing depends on what it finds, see `Sym.meeting`. -/
def seek (c : Code) (pc : Nat) : Nat → Bool → List Loop → Sym → Option Sym
  | 0, _, _, _ => none
  | n+1, hot, hs, s =>
    if s.pc = pc then some s else
    match if hot then none else c.headAt s with
    | some k =>
      if (returns s hs).isSome then none else
      if k.passed then seek c pc n true hs (s.named k.names) else
      match s.arrive k with
      | .ok (h,_) => seek c pc n true (h :: hs) h.head
      | .error _ => none
    | none =>
    match symStep c s with
    | .ask q => (seek c pc n true hs (s.assume (q.fact true))).or (seek c pc n true hs (s.assume (q.fact false)))
    | .gas => seek c pc n false hs s.reading
    | .go cost guard t => seek c pc n false hs (s.charge cost guard t).tidy
    | .copy cost t => seek c pc n false hs (s.pay cost t)
    | _ => none

/-- Whether both sides of the branch at `s` come to `h` with the same words, as far as these are numbers. After a jump
the word on top of the stack is a number if the condition of the jump says so, as for a test that is needed again
later. The common state would take the number of one side, without its condition, and the other side could not go there. -/
def Sym.agrees (c : Code) (n : Nat) (s : Sym) (h : Loop) : Bool :=
  match symStep c s with
  | .ask q => [true,false].all fun b => match seek c h.cut.pc n true [] (s.assume (q.fact b)) with
    | some t => h.similar t
    | none => true
  | _ => true

/-- The branch at `s` whose paths go on as one. -/
def Sym.parting (c : Code) (n : Nat) (hs : List Loop) (s : Sym) : Option Loop :=
  match c.splitAt s.pc with
  | none => none
  | some k =>
    if hs.any fun h => h.waits && h.cut.pc = k.pc then none else
    match seek c k.pc n true [] s with
    | none => none
    | some t => match s.meeting t k with
      | .ok h => if s.agrees c n h then some h else none
      | .error _ => none

/-- `loops` are the heads that the path has passed, the last one first. A path
that is `hot` has just arrived at one and goes on from there. -/
def walk (c : Code) : Nat → Bool → List Loop → Sym → Except String (List Leaf)
  | 0, _, _, s => .error s!"pc {s.pc}: step limit"
  | n+1, hot, hs, s =>
    match if hot then none else c.headAt s with
    | some k =>
      match returns s hs with
      | some (.ok l) => .ok [l]
      | some (.error e) => .error e
      | none =>
        if k.passed then walk c n true hs (s.named k.names) else
        match s.arrive k with
        | .error e => .error e
        | .ok (h,l) =>
          match walk c n true (h :: hs) h.head with
          | .error e => .error e
          | .ok ls => .ok (l :: ls)
    | none =>
    match symStep c s with
    | .stuck why => .error s!"pc {s.pc}: {why}"
    | .stop cost k data =>
      .ok [⟨{s with cost := s.cost+cost, need := max s.need (s.cost+cost)},k,data,none⟩]
    | .ask q =>
      match s.parting c n hs with
      | some h =>
        match walk c n true (h :: hs) (s.assume (q.fact true)), walk c n true (h :: hs) (s.assume (q.fact false)),
          walk c n true (h.begin :: hs) h.head with
        | .ok a, .ok b, .ok r => .ok (a ++ b ++ r)
        | .error e, _, _ | _, .error e, _ | _, _, .error e => .error e
      | none =>
      match walk c n true hs (s.assume (q.fact true)), walk c n true hs (s.assume (q.fact false)) with
      | .ok a, .ok b => .ok (a ++ b)
      | .error e, _ | _, .error e => .error e
    | .gas =>
      if s.stack.length < 1024 ∧ s.within s.vars then walk c n false hs s.reading
      else .error s!"pc {s.pc}: stack limit"
    | .call cost t =>
      if s.within s.vars ∧ t.within t.vars then
        match walk c n false hs (s.pay cost t) with
        | .error e => .error e
        | .ok ls => if t.opens then .ok (s.offers cost t :: ls) else .ok ls
      else .error s!"pc {s.pc}: scope of a call"
    | .make cost t =>
      if s.within s.vars ∧ t.within t.vars then walk c n false hs (s.pay cost t)
      else .error s!"pc {s.pc}: scope of a call"
    | .aid cost guard law args t =>
      if s.within s.vars ∧ t.within t.vars ∧ args.all (W.within s.vars) then
        match walk c n false hs (s.lend cost guard t) with
        | .error e => .error e
        | .ok ls => .ok (s.begs law args :: ls)
      else .error s!"pc {s.pc}: scope of a call"
    | .copy cost t =>
      if s.within s.vars ∧ t.within t.vars ∧ c.weighs t.pc then walk c n false hs (s.pay cost t)
      else .error s!"pc {s.pc}: scope of a copy by a call"
    | .go cost guard t =>
      -- the price at a computed place holds for the longest answer that somebody can give, and most are short
      if t.stack.length ≤ 1024 ∧ (cost ≤ dearest ∨ t.flat = false) then walk c n false hs (s.charge cost guard t).tidy
      else .error s!"pc {s.pc}: {if t.stack.length ≤ 1024 then tooDear else "stack limit"}"

def exec (c : Code) (n : Nat) (s : Sym) : Except String (List Leaf) := walk c n false [] s

variable [H : Hash] {ρ : Val} {s t : Sym} {p q : Process} {c : Code} {ls : List Leaf}

/-- Physical bounds that hold for every entered frame. -/
def Val.with (ρ : Val) (n v : Nat) : Val := {ρ with var := fun i => if i = n then v else ρ.var i}

omit H in
theorem Val.with_agree (ρ : Val) {n : Nat} (pos : 0 < n) (v : Nat) : Agree n ρ (ρ.with n v) :=
  ⟨pos,rfl,rfl,fun _ _ => rfl,fun _ lt => ite_eq_right (Nat.ne_of_lt lt),fun _ _ => rfl,fun _ _ => rfl,rfl⟩

omit H in
theorem Val.WF.with {ρ : Val} (h : ρ.WF) {n v : Nat} (small : v < modulus) : (ρ.with n v).WF := by
  refine ⟨h.gas,h.value,h.funds,fun b => ?_,h.short,h.heard,fun i => ?_,h.store,h.tstore,h.rich⟩
  · have := h.size b
    cases b <;> exact this
  · change (if i = n then v else ρ.var i) < modulus
    split
    · exact small
    · exact h.var i

/-- What an execution from `p` did, described by a leaf. `j` is the checkpoint
of the frame, which every failure restores. -/
inductive Leaf.Ends (σ : Val) (j : Journal) (p : Process) (l : Leaf) : Prop where
  | short (out : eval j p = some ⟨j,.exception,0,p.observations⟩)
      (low : σ.frame.gas < l.state.need)
  | fault (q : Process) (at_ : At σ l.state q) (kind : l.kind = .fault) (out : eval j p = some ⟨j,.exception,0,p.observations⟩)
  | done (q : Process) (left : Nat) (at_ : At σ l.state q) (seen : q.observations = p.observations)
      (kind : l.kind ≠ .fault) (out : eval j p = some (close j q (l.kind.exit (l.data.den σ)) left))
      (paid : σ.frame.gas ≤ left + l.state.cost) (ran : Sound.Steps p q)
      (stop : ∃ m, step q = .halt (l.kind.exit (l.data.den σ)) m) (within : l.state.cost ≤ l.state.need)

def Covers (ρ : Val) (vars : Nat) (j : Journal) (p : Process) (ls : List Leaf) : Prop :=
  ∃ σ, Agree vars ρ σ ∧ σ.WF ∧ ∃ l ∈ ls, l.state.holds σ ∧ l.Ends σ j p

theorem W.idles_den (wf : ρ.WF) (path : s.holds ρ) {m : Nat} {a : W} (h : a.idles s.path m = true) :
    (W.lit m).den ρ &&& a.den ρ = a.den ρ := by
  simp only [W.idles,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  obtain ⟨⟨small,all⟩,le⟩ := h
  have r := a.range_has wf path 8
  have lt : a.den ρ < 2^(m+1).log2 := by rw [← all]; exact Nat.lt_succ_of_le (Nat.le_trans r.2 le)
  have e : m = 2^(m+1).log2-1 := Nat.eq_sub_of_add_eq all
  rw [W.den,Nat.mod_eq_of_lt small,e,Nat.and_comm,Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt lt]

theorem W.unmask_den (wf : ρ.WF) (path : s.holds ρ) (t : W) : (t.unmask s.path).den ρ = t.den ρ := by
  unfold unmask
  split
  · split
    · next h => rw [W.den,Bin.eval,W.idles_den wf path h]
    · rfl
  · split
    · next h => rw [W.den,Bin.eval,Nat.and_comm,W.idles_den wf path h]
    · rfl
  · rfl

theorem W.remains_lt (wf : ρ.WF) (path : s.holds ρ) {a b : W} (h : a.remains s.path b = true) : a.den ρ < b.den ρ := by
  have same : (match a with | .var i => (named s.path i).getD a | _ => a).den ρ = a.den ρ := by
    split
    · next i =>
      cases e : named s.path i with
      | none => rfl
      | some w => exact (named_den path e).symm
    · rfl
  unfold remains at h
  rw [← same]
  split at h
  · next x d e =>
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨rfl,pos⟩ := h
    have pos := Nat.lt_of_lt_of_le pos (d.range_has wf path 8).1
    rw [e,W.den,Bin.eval,if_neg (Nat.ne_of_gt pos)]
    exact Nat.mod_lt _ pos
  · cases h

theorem W.rest_den (wf : ρ.WF) (path : s.holds ρ) (t : W) : (t.rest s.path).den ρ = t.den ρ := by
  unfold rest
  split
  · split
    · next h => exact (if_pos (W.remains_lt wf path h)).symm
    · rfl
  · split
    · next h => exact (if_pos (W.remains_lt wf path h)).symm
    · rfl
  · rfl

theorem W.neutral_den (wf : ρ.WF) (t : W) : t.neutral.den ρ = t.den ρ := by
  have small (a : W) : a.den ρ % modulus = a.den ρ := Nat.mod_eq_of_lt (W.den_lt wf a)
  have zero : (W.lit 0).den ρ = 0 := by rw [W.den]; decide
  have one : (W.lit 1).den ρ = 1 := by rw [W.den]; decide
  have bin (op : Bin) (a b : W) : (W.bin op a b).den ρ = op.eval (a.den ρ) (b.den ρ) := by rw [W.den]
  unfold neutral
  split
  case h_7 => exact rfl
  all_goals simp only [bin,Bin.eval,zero,one,Nat.add_zero,Nat.zero_add,Nat.sub_zero,Nat.add_mod_right,Nat.mul_one,
        Nat.one_mul,Nat.div_one,small]

theorem W.remains_lt (wf : ρ.WF) (path : s.holds ρ) {a b : W} (h : a.remains s.path b = true) : a.den ρ < b.den ρ := by
  have same : (match a with | .var i => (named s.path i).getD a | _ => a).den ρ = a.den ρ := by
    split
    · next i =>
      cases e : named s.path i with
      | none => rfl
      | some w => exact (named_den path e).symm
    · rfl
  unfold remains at h
  rw [← same]
  split at h
  · next x d e =>
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨rfl,pos⟩ := h
    have pos := Nat.lt_of_lt_of_le pos (d.range_has wf path 8).1
    rw [e,W.den,Bin.eval,if_neg (Nat.ne_of_gt pos)]
    exact Nat.mod_lt _ pos
  · cases h

theorem W.rest_den (wf : ρ.WF) (path : s.holds ρ) (t : W) : (t.rest s.path).den ρ = t.den ρ := by
  unfold rest
  split
  · split
    · next h => exact (if_pos (W.remains_lt wf path h)).symm
    · rfl
  · split
    · next h => exact (if_pos (W.remains_lt wf path h)).symm
    · rfl
  · rfl

theorem W.resolve_den (wf : ρ.WF) (path : s.holds ρ) (t : W) :
    (t.resolve s.path).den ρ = t.den ρ := by
  have fixed (u : W) : (let r := u.range s.path 8; if r.1 = r.2 then W.lit r.1 else u).den ρ = u.den ρ := by
    have r := u.range_has wf path 8
    have small := W.den_lt wf u
    dsimp only
    split
    · next e =>
      have : (W.range s.path 8 u).1 = u.den ρ := Nat.le_antisymm r.1 (e ▸ r.2)
      rw [this,W.den,Nat.mod_eq_of_lt small]
    · rfl
  have signed (a b : W) {p q : Bool} (ha : (a.range s.path 8).sign = some p) (hb : (b.range s.path 8).sign = some q) :
      (if p = q then W.mkBin .lt a b else .lit (if p then 1 else 0)).den ρ = flag (signedWord (a.den ρ) < signedWord (b.den ρ)) := by
    have xa := a.range_has wf path 8
    have xb := b.range_has wf path 8
    have la := W.den_lt wf a
    have lb := W.den_lt wf b
    split
    · next e =>
      subst e
      rw [W.mkBin_den]
      exact (flag_congr (signed_lt ha hb xa xb la lb)).symm
    · next ne =>
      have := Range.below_has xa xb la lb
      unfold Range.below at this
      rw [ha,hb] at this
      simp only [ne,↓reduceIte] at this
      cases p <;> simp only [Bool.false_eq_true,↓reduceIte,Range.Has] at this ⊢ <;> rw [W.den]
      · rw [show 0 % modulus = 0 by decide]; omega
      · rw [show 1 % modulus = 1 by decide]; omega
  unfold resolve
  split
  · next a b =>
    split
    · next ha hb => rw [signed a b ha hb,W.den]; rfl
    · rfl
  · next b a =>
    split
    · next ha hb => rw [signed a b ha hb,W.den]; rfl
    · rfl
  iterate 3 exact (fixed _).trans ((W.rest_den wf path _).trans ((W.neutral_den wf _).trans ((W.unmask_den wf path _).trans ((W.jumpless_den wf path _).trans (W.cancel_den wf _)))))
  · rfl

theorem At.settle (h : At ρ s p) (wf : ρ.WF) (path : s.holds ρ) : At ρ s.settle p := by
  unfold Sym.settle
  split
  · next t r st =>
    refine ⟨h.env,h.pc,?_,h.mem,h.ret,h.links.same rfl rfl rfl rfl rfl rfl⟩
    rw [h.stack,st]
    exact congrArg (· :: _) (W.resolve_den wf path t).symm
  · exact h

omit H in
theorem Sym.settle_same (s : Sym) : s.settle.path = s.path ∧ s.settle.vars = s.vars ∧
    s.settle.cost = s.cost ∧ s.settle.need = s.need := by
  unfold settle; split <;> exact ⟨rfl,rfl,rfl,rfl⟩

theorem assume_holds (wf : ρ.WF) (path : s.holds ρ) {f : Fact} (h : f.holds ρ) :
    (s.assume f).holds ρ := by
  intro g mem
  rcases List.mem_cons.mp mem with rfl | mem
  · exact h
  rcases List.mem_append.mp mem with mem | mem
  · exact Fact.parts_holds wf path h g mem
  · exact path g mem

/-- A named value is chosen by extending the valuation. -/
theorem label_step (wf : ρ.WF) (path : s.holds ρ) (pos : 0 < s.vars) :
    ∃ σ, Agree s.vars ρ σ ∧ σ.WF ∧ s.label.holds σ ∧ 0 < s.label.vars ∧
      s.vars ≤ s.label.vars ∧ s.label.cost = s.cost ∧ s.label.need = s.need ∧
      (∀ p, At ρ s p → At σ s.label p) ∧ (Kept ρ s → Kept σ s.label) := by
  unfold Sym.label
  split
  next t r st =>
    split
    · next ok =>
      simp only [Bool.and_eq_true] at ok
      have agree := ρ.with_agree pos (t.den ρ)
      have scope := ok.2
      have top : t.within s.vars = true := by
        have all := ok.2
        simp only [Sym.within,Bool.and_eq_true] at all
        exact List.all_eq_true.mp all.1.1.1.1.1.1.1.1.1.1.1.2 t (by rw [st]; exact List.mem_cons_self)
      have var : (ρ.with s.vars (t.den ρ)).var s.vars = t.den ρ := ite_eq_left rfl
      refine ⟨ρ.with s.vars (t.den ρ),agree,wf.with (W.den_lt wf t),?_,Nat.succ_pos _,
        Nat.le_succ _,rfl,rfl,fun p h => ?_,fun k => (agree.kept (s := s) scope k :)⟩
      · intro f mem
        rcases List.mem_cons.mp mem with rfl | m
        · exact var.trans (agree.den top).symm
        · exact agree.holds scope path f m
      · have h := agree.at_ scope h
        refine ⟨h.env,h.pc,?_,h.mem,h.ret,h.links.same rfl rfl rfl rfl rfl rfl⟩
        rw [h.stack,st]
        change _ :: _ = _ :: _
        rw [agree.den top]
        exact congrArg (· :: _) var.symm
    · exact ⟨ρ,.refl pos ρ,wf,path,pos,Nat.le_refl _,rfl,rfl,fun _ h => h,id⟩
  · exact ⟨ρ,.refl pos ρ,wf,path,pos,Nat.le_refl _,rfl,rfl,fun _ h => h,id⟩

theorem tidy_step (wf : ρ.WF) (path : s.holds ρ) (pos : 0 < s.vars) :
    ∃ σ, Agree s.vars ρ σ ∧ σ.WF ∧ s.tidy.holds σ ∧ 0 < s.tidy.vars ∧
      s.vars ≤ s.tidy.vars ∧ s.tidy.cost = s.cost ∧ s.tidy.need = s.need ∧
      (∀ p, At ρ s p → At σ s.tidy p) ∧ (Kept ρ s → Kept σ s.tidy) := by
  obtain ⟨a,b,c,d⟩ := s.settle_same
  have := label_step (s := s.settle) wf (by unfold Sym.holds; rw [a]; exact path) (by rw [b]; exact pos)
  rw [b,c,d] at this
  obtain ⟨σ,ag,wf',hold,pos',le,cost,need,at_,kept⟩ := this
  exact ⟨σ,ag,wf',hold,pos',le,cost,need,fun p h => at_ p (h.settle wf path),
    fun k => kept (k.grow (by unfold Sym.settle; split <;> rfl) ⟨[],by unfold Sym.settle; split <;> rfl⟩)⟩

theorem nameAt_step (i : Nat) (wf : ρ.WF) (path : s.holds ρ) (pos : 0 < s.vars) :
    ∃ σ, Agree s.vars ρ σ ∧ σ.WF ∧ (s.nameAt i).holds σ ∧ 0 < (s.nameAt i).vars ∧
      s.vars ≤ (s.nameAt i).vars ∧ (s.nameAt i).cost = s.cost ∧ (s.nameAt i).need = s.need ∧
      (∀ p, At ρ s p → At σ (s.nameAt i) p) ∧ (Kept ρ s → Kept σ (s.nameAt i)) := by
  have stay : ∃ σ, Agree s.vars ρ σ ∧ σ.WF ∧ s.holds σ ∧ 0 < s.vars ∧ s.vars ≤ s.vars ∧ s.cost = s.cost ∧
      s.need = s.need ∧ (∀ p, At ρ s p → At σ s p) ∧ (Kept ρ s → Kept σ s) :=
    ⟨ρ,.refl pos ρ,wf,path,pos,Nat.le_refl _,rfl,rfl,fun _ h => h,id⟩
  unfold Sym.nameAt
  split
  · exact stay
  · exact stay
  · exact stay
  next t _ _ st =>
  split
  · next scope =>
    have agree := ρ.with_agree pos (t.den ρ)
    have all := scope
    simp only [Sym.within,Bool.and_eq_true] at all
    have inside : t.within s.vars = true := List.all_eq_true.mp all.1.1.1.1.1.1.1.1.1.1.1.2 t (List.mem_of_getElem? st)
    have var : (ρ.with s.vars (t.den ρ)).var s.vars = t.den ρ := ite_eq_left rfl
    refine ⟨ρ.with s.vars (t.den ρ),agree,wf.with (W.den_lt wf t),?_,Nat.succ_pos _,
      Nat.le_succ _,rfl,rfl,fun p h => ?_,fun k => (agree.kept (s := s) scope k :)⟩
    · intro f mem
      rcases List.mem_cons.mp mem with rfl | m
      · exact var.trans (agree.den inside).symm
      · exact agree.holds scope path f m
    · have h := agree.at_ scope h
      refine ⟨h.env,h.pc,?_,h.mem,h.ret,h.links.same rfl rfl rfl rfl rfl rfl⟩
      rw [h.stack]
      change _ = (s.stack.set i (.var s.vars)).map _
      apply List.ext_getElem?
      intro j
      rw [List.getElem?_map,List.getElem?_map,List.getElem?_set]
      split
      · next e =>
        subst e
        rw [st]
        have lt : i < s.stack.length := (List.getElem?_eq_some_iff.mp st).1
        rw [ite_eq_left lt]
        exact congrArg some ((agree.den inside).trans var.symm)
      · rfl
  · exact stay

theorem named_step (is : List Nat) (wf : ρ.WF) (path : s.holds ρ) (pos : 0 < s.vars) :
    ∃ σ, Agree s.vars ρ σ ∧ σ.WF ∧ (s.named is).holds σ ∧ 0 < (s.named is).vars ∧
      s.vars ≤ (s.named is).vars ∧ (s.named is).cost = s.cost ∧ (s.named is).need = s.need ∧
      (∀ p, At ρ s p → At σ (s.named is) p) ∧ (Kept ρ s → Kept σ (s.named is)) := by
  induction is generalizing s ρ with
  | nil => exact ⟨ρ,.refl pos ρ,wf,path,pos,Nat.le_refl _,rfl,rfl,fun _ h => h,id⟩
  | cons i is ih =>
    obtain ⟨σ,ag,wf',path',pos',le,cost,need,at_,kept⟩ := nameAt_step i wf path pos
    obtain ⟨τ,ag',wf'',path'',pos'',le',cost',need',at',kept'⟩ := ih wf' path' pos'
    exact ⟨τ,ag.trans ag' le,wf'',path'',pos'',Nat.le_trans le le',cost'.trans cost,need'.trans need,
      fun p h => at' p (at_ p h),fun k => kept' (kept k)⟩

theorem At.keep (h : At ρ s p) (pc : t.pc = s.pc) (stack : t.stack = s.stack)
    (mem : t.mem = s.mem) (ret : t.ret = s.ret) (a : t.writes = s.writes)
    (b : t.twrites = s.twrites) (d : t.warm = s.warm) (e : t.logs = s.logs)
    (f : t.epoch = s.epoch) (g : t.outer = s.outer) (k : t.asks = s.asks := by rfl)
    (l : t.sent = s.sent := by rfl) (m : t.high = s.high := by rfl) (n : t.loose = s.loose := by rfl) : At ρ t p :=
  ⟨h.env,by rw [pc]; exact h.pc,by rw [stack]; exact h.stack,by rw [mem,m,n]; exact h.mem,
    by simp only [Sym.returned,ret]; exact h.ret,h.links.same a b d e f g k l⟩

theorem Leaf.Ends.back {σ : Val} {j : Journal} {l : Leaf} (act : step p = .next q) (h : l.Ends σ j q) :
    l.Ends σ j p := by
  have same := eval_next act j
  have seen := historyNext act
  cases h with
  | short out low => exact .short (same.trans (by rw [out,seen])) low
  | fault r at_ kind out => exact .fault r at_ kind (same.trans (by rw [out,seen]))
  | done r left at_ s kind out paid ran stop within =>
    exact .done r left at_ (s.trans seen) kind (same.trans out) paid (.next act ran) stop within

/-- Some answer to a call is always possible, for example a failure. -/
theorem answer_some {cost : Nat} (act : symStep c s = .call cost t) (scope : s.within s.vars = true)
    (wf : ρ.WF) (path : s.holds ρ) (pos : 0 < s.vars) :
    ∃ σ, Agree s.vars ρ σ ∧ σ.WF ∧ (s.pay cost t).holds σ ∧ s.vars ≤ t.vars := by
  obtain ⟨o,_,_,_,_,_,run⟩ := symStep_call act
  obtain ⟨p,_,after,_⟩ := Operands.placed run
  have vars : s.vars ≤ t.vars := by rw [after]; exact Nat.le_add_right _ 2
  have path_ : t.path = .test (.bin .lt (.var s.vars) (.lit 2)) true :: s.path := by rw [after]; rfl
  have agree : Agree s.vars ρ (ρ.hears s.vars ρ.base 0 0 [] []) := Val.hears_agree pos
  refine ⟨_,agree,wf.hears pos (by decide) (by decide) (by decide) (by decide) (wf.store 0) (wf.tstore 0) (wf.rich 0),?_,vars⟩
  intro f m
  change f ∈ t.path at m
  rw [path_] at m
  rcases List.mem_cons.mp m with rfl | m
  · change Bin.eval .lt (W.den _ (.var s.vars)) (W.den _ (.lit 2)) ≠ 0
    rw [W.den,W.den,show (ρ.hears s.vars ρ.base 0 0 [] []).var s.vars = 0 from ite_eq_left rfl]
    decide
  · exact agree.holds scope path f m

theorem copy_some {cost : Nat} (act : symStep c s = .copy cost t) : t.path = s.path ∧ s.vars ≤ t.vars := by
  obtain ⟨o,_,_,_,_,_,run⟩ := symStep_dials (m := .copy cost t) trivial act
  obtain ⟨e⟩ := Operands.echoes run
  rw [e.after]; exact ⟨rfl,Nat.le_add_right _ 2⟩

/-- A library can always fail. Then nothing is known about its answer. -/
theorem aid_some {cost guard : Nat} {law : Law} {args : List W} (act : symStep c s = .aid cost guard law args t)
    (scope : s.within s.vars = true) (wf : ρ.WF) (path : s.holds ρ) (pos : 0 < s.vars) :
    ∃ σ, Agree s.vars ρ σ ∧ σ.WF ∧ (s.lend cost guard t).holds σ ∧ s.vars ≤ t.vars := by
  obtain ⟨o,_,_,_,_,_,⟨h⟩⟩ := symStep_aid act
  have vars : s.vars ≤ t.vars := (congrArg Sym.vars h.after).symm ▸ Nat.le_add_right s.vars 2
  have path_ : t.path = .law h.aid.fact (h.aid.words s.vars args) :: .test (.bin .lt (.var s.vars) (.lit 2)) true :: s.path :=
    congrArg Sym.path h.after
  have agree : Agree s.vars ρ (ρ.hears s.vars ρ.base 0 0 [] []) := Val.hears_agree pos
  have zero : (ρ.hears s.vars ρ.base 0 0 [] []).var s.vars = 0 := ite_eq_left rfl
  refine ⟨_,agree,wf.hears pos (by decide) (by decide) (by decide) (by decide) (wf.store 0) (wf.tstore 0) (wf.rich 0),?_,vars⟩
  intro f m
  change f ∈ t.path at m
  rw [path_] at m
  rcases List.mem_cons.mp m with rfl | m
  · exact .inl zero
  rcases List.mem_cons.mp m with rfl | m
  · change Bin.eval .lt (W.den _ (.var s.vars)) (W.den _ (.lit 2)) ≠ 0
    rw [W.den,W.den,zero]
    decide
  · exact agree.holds scope path f m

omit H in
/-- The leaves after the call of a library, and the one for the call itself. -/
theorem walk_begs {r : Except String (List Leaf)} {law : Law} {args : List W}
    (run : (match r with | .error e => .error e | .ok ls => .ok (s.begs law args :: ls)) = Except.ok ls) :
    ∃ ls', r = .ok ls' ∧ (∀ l ∈ ls', l ∈ ls) ∧ s.begs law args ∈ ls := by
  split at run <;> cases run
  next ls' => exact ⟨ls',rfl,fun _ m => List.mem_cons_of_mem _ m,List.mem_cons_self⟩

omit H in
theorem parting_made {hs : List Loop} {n : Nat} {h : Loop} (e : s.parting c n hs = some h) :
    h.waits = true ∧ h.from_.path = s.path ∧ h.from_.vars = s.vars ∧ h.from_.asks = s.asks ∧
      s.need ≤ h.from_.need ∧ ∃ l, h.Made l := by
  unfold Sym.parting at e
  split at e
  · contradiction
  split at e
  · contradiction
  split at e
  · contradiction
  split at e
  · next made =>
    split at e <;> cases e
    exact meeting_made made
  · contradiction

omit H in
/-- The leaves after a call, and the one for the call itself. -/
theorem walk_offers {r : Except String (List Leaf)} {cost : Nat}
    (run : (match r with
      | .error e => .error e
      | .ok ls => if t.opens then .ok (s.offers cost t :: ls) else .ok ls) = Except.ok ls) :
    ∃ ls', r = .ok ls' ∧ (∀ l ∈ ls', l ∈ ls) ∧ (t.opens = true → s.offers cost t ∈ ls) := by
  split at run
  · contradiction
  · next ls' =>
    refine ⟨ls',rfl,?_⟩
    split at run <;> cases run
    · exact ⟨fun _ m => List.mem_cons_of_mem _ m,fun _ => List.mem_cons_self⟩
    · next no => exact ⟨fun _ m => m,fun h => absurd h no⟩

/-- A leaf below a state costs as much as the state, unless it ends a round. -/
def Reach (hs : List Loop) (need : Nat) (l : Leaf) : Prop :=
  need ≤ l.state.need ∨ ∃ pre h outer t, hs = pre ++ h :: outer ∧ h.waits = false ∧ h.Closed t l ∧ need ≤ t.need

omit H in
theorem Reach.down {hs : List Loop} {m n : Nat} {l : Leaf} (h : Reach hs n l) (le : m ≤ n) : Reach hs m l :=
  h.imp (Nat.le_trans le) fun ⟨a,b,c,d,e,w,f,g⟩ => ⟨a,b,c,d,e,w,f,Nat.le_trans le g⟩

omit H in
/-- No round ends at a head that still waits. -/
theorem Reach.drop {h : Loop} {hs : List Loop} {n : Nat} {l : Leaf} (waits : h.waits = true)
    (r : Reach (h :: hs) n l) : Reach hs n l := by
  refine r.imp id fun ⟨pre,g,outer,t,e,w,cl,le⟩ => ?_
  cases pre with
  | nil => cases e; rw [waits] at w; contradiction
  | cons x pre => cases e; exact ⟨pre,g,outer,t,rfl,w,cl,le⟩

/-- Purely symbolic: some leaf below a reachable state is itself reachable and
its price dominates the price so far. This turns an early exhaustion into a
bound on the gas at entry. -/
theorem walk_leaf {n : Nat} {hot : Bool} {hs : List Loop} (run : walk c n hot hs s = .ok ls) (wf : ρ.WF)
    (path : s.holds ρ) (pos : 0 < s.vars) :
    ∃ σ, Agree s.vars ρ σ ∧ σ.WF ∧ ∃ l ∈ ls, l.state.holds σ ∧ Reach hs s.need l := by
  induction n generalizing s ls ρ hot hs with
  | zero => contradiction
  | succ n ih =>
    rw [walk] at run
    split at run
    · -- the head of a loop
      rename_i k _
      split at run
      · next l back =>
        cases run
        obtain ⟨pre,h,outer,e,⟨w,ok⟩ | ⟨w,ok⟩⟩ := returns_some back
        · obtain ⟨now,g,_,rfl⟩ := ok.now
          exact ⟨ρ,.refl pos ρ,wf,_,List.mem_singleton_self _,path,.inr ⟨pre,h,outer,s,e,w,ok,Nat.le_refl _⟩⟩
        · obtain ⟨now,_,rfl⟩ := ok.now
          exact ⟨ρ,.refl pos ρ,wf,_,List.mem_singleton_self _,path,.inl ok.need⟩
      · contradiction
      split at run
      · obtain ⟨σ,ag,wf',path',pos',le,_,need,_⟩ := named_step k.names wf path pos
        obtain ⟨τ,ag',wf'',l,mem,ok,le'⟩ := ih run wf' path' pos'
        rw [need] at le'
        exact ⟨τ,ag.trans ag' le,wf'',l,mem,ok,le'⟩
      split at run
      · contradiction
      next h l made =>
      split at run <;> cases run
      obtain ⟨rfl,rfl,ok⟩ := arrive_made made
      obtain ⟨now,_,rfl⟩ := ok.now
      refine ⟨ρ,.refl pos ρ,wf,_,List.mem_cons_self,path,.inl ?_⟩
      change _ ≤ h.head.need
      rw [ok.head]; exact Nat.le_max_left _ _
    split at run
    · contradiction
    · cases run
      exact ⟨ρ,.refl pos ρ,wf,_,List.mem_singleton_self _,path,.inl (Nat.le_max_left _ _)⟩
    · next q act =>
      split at run
      · next h parts =>
        obtain ⟨waits,_⟩ := parting_made parts
        split at run <;> cases run
        next a b r ha hb hr =>
        rcases q.total ρ with f | f
        · obtain ⟨σ,ag,wf,l,mem,ok,le⟩ := ih ha wf (s := s.assume (q.fact true))
            (assume_holds wf path f) pos
          exact ⟨σ,ag,wf,l,List.mem_append_left _ (List.mem_append_left _ mem),ok,le.drop waits⟩
        · obtain ⟨σ,ag,wf,l,mem,ok,le⟩ := ih hb wf (s := s.assume (q.fact false))
            (assume_holds wf path f) pos
          exact ⟨σ,ag,wf,l,List.mem_append_left _ (List.mem_append_right _ mem),ok,le.drop waits⟩
      split at run <;> cases run
      next a b ha hb =>
      rcases q.total ρ with h | h
      · obtain ⟨σ,ag,wf,l,mem,ok,le⟩ := ih ha wf (s := s.assume (q.fact true))
          (assume_holds wf path h) pos
        exact ⟨σ,ag,wf,l,List.mem_append_left _ mem,ok,le⟩
      · obtain ⟨σ,ag,wf,l,mem,ok,le⟩ := ih hb wf (s := s.assume (q.fact false))
          (assume_holds wf path h) pos
        exact ⟨σ,ag,wf,l,List.mem_append_right _ mem,ok,le⟩
    · split at run <;> try contradiction
      next ok =>
      have agree := ρ.with_agree pos 0
      obtain ⟨σ,ag,wf,l,mem,ok,le⟩ := ih run (wf.with (n := s.vars) (v := 0) (by decide))
        (have h := agree.holds ok.2 path; h) (Nat.succ_pos s.vars)
      exact ⟨σ,agree.trans ag (Nat.le_succ s.vars),wf,l,mem,ok,
        le.down (Nat.le_max_left _ _)⟩
    · next cost t act =>
      split at run
      · next ok =>
        obtain ⟨ls',run,sub,_⟩ := walk_offers run
        obtain ⟨σ,ag,wf',path',le⟩ := answer_some act ok.1 wf path pos
        obtain ⟨τ,ag',wf'',l,mem,ok,le'⟩ := ih run wf' path' (Nat.lt_of_lt_of_le pos le)
        exact ⟨τ,ag.trans ag' le,wf'',l,sub l mem,ok,le'.down (Nat.le_max_left _ _)⟩
      · contradiction
    · next cost t act =>
      split at run
      · next ok =>
        obtain ⟨σ,ag,wf',path',le⟩ := make_some act ok.1 wf path pos
        obtain ⟨τ,ag',wf'',l,mem,ok,le'⟩ := ih run wf' (s := s.pay cost t) path' (Nat.lt_of_lt_of_le pos le)
        exact ⟨τ,ag.trans ag' le,wf'',l,mem,ok,le'.down (Nat.le_max_left _ _)⟩
      · contradiction
    · next cost guard law args t act =>
      split at run
      · next ok =>
        obtain ⟨ls',run,sub,_⟩ := walk_begs run
        obtain ⟨σ,ag,wf',path',le⟩ := aid_some act ok.1 wf path pos
        obtain ⟨τ,ag',wf'',l,mem,ok,le'⟩ := ih run wf' path' (Nat.lt_of_lt_of_le pos le)
        exact ⟨τ,ag.trans ag' le,wf'',l,sub l mem,ok,le'.down (Nat.le_max_left _ _)⟩
      · contradiction
    · next cost t act =>
      split at run
      · obtain ⟨path',le⟩ := copy_some act
        obtain ⟨τ,ag',wf'',l,mem,ok,le'⟩ := ih run wf (s := s.pay cost t) (by unfold Sym.holds Sym.pay; dsimp only; rw [path']; exact path)
          (Nat.lt_of_lt_of_le pos le)
        exact ⟨τ,(Agree.refl pos ρ).trans ag' le,wf'',l,mem,ok,le'.down (Nat.le_max_left _ _)⟩
      · contradiction
    · next cost guard t act =>
      split at run
      · obtain ⟨σ,ag,wf',path',pos',le,_,need,_⟩ := tidy_step (s := s.charge cost guard t) wf
          path pos
        obtain ⟨τ,ag',wf'',l,mem,ok,le'⟩ := ih run wf' path' pos'
        rw [need] at le'
        exact ⟨τ,ag.trans ag' le,wf'',l,mem,ok,le'.down (Nat.le_max_left _ _)⟩
      · contradiction

theorem exec_leaf {n : Nat} {hot : Bool} (run : walk c n hot [] s = .ok ls) (wf : ρ.WF) (path : s.holds ρ)
    (pos : 0 < s.vars) :
    ∃ σ, Agree s.vars ρ σ ∧ σ.WF ∧ ∃ l ∈ ls, l.state.holds σ ∧ s.need ≤ l.state.need := by
  obtain ⟨σ,ag,wf,l,mem,ok,le⟩ := walk_leaf run wf path pos
  exact ⟨σ,ag,wf,l,mem,ok,le.resolve_right fun ⟨pre,_,_,_,e,_⟩ => by cases pre <;> contradiction⟩

set_option maxHeartbeats 800000 in
/-- For code that calls nobody. -/
theorem walk_sound {n : Nat} {hot : Bool} (closed : c.outside = none) (plain : c.cuts = []) (run : walk c n hot [] s = .ok ls) (wf : ρ.WF) (path : s.holds ρ)
    (pos : 0 < s.vars) (img : c.For (Execution.image p)) (h : Rep ρ s p) (j : Journal)
    (asked : ∀ b ∈ Storage.hashed j p, b ∈ ρ.asked) :
    Covers ρ s.vars j p ls := by
  induction n generalizing s ls ρ p hot with
  | zero => contradiction
  | succ n ih =>
    have sound := step_sound h.toAt wf path (fun ne => absurd closed ne) (h.toAt.purse closed) (fun b e => asked b (Storage.hashed_here e)) img
    have h' := h
    have none_ : (if hot then none else c.headAt s) = none := by
      unfold Code.headAt Code.cutAt; rw [plain]; cases hot <;> rfl
    rw [walk,none_] at run
    dsimp only at run
    split at run <;> rename_i act <;> rw [act] at sound
    · contradiction
    · -- halt
      rename_i cost k data
      cases run
      have gas := h.gas
      refine ⟨ρ,.refl pos ρ,wf,_,List.mem_singleton_self _,path,?_⟩
      by_cases ne : k = .fault
      · subst ne
        exact .fault p (h.keep rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) rfl (halt sound j)
      have ⟨paid,le,stop⟩ : ∃ d, d ≤ cost ∧ step p = if p.env.gas < d then .halt .exception 0
          else .halt (k.exit (data.den ρ)) (p.env.gas-d) := by
        cases k
        · exact sound
        · exact sound
        · exact absurd rfl ne
      split at stop
      · refine .short (halt stop j) ?_
        change _ < max s.need (s.cost+cost)
        omega
      · refine .done p _ (h.keep rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) rfl ne (halt stop j) ?_ (.refl _) ⟨_,stop⟩ (Nat.le_max_right _ _)
        change _ ≤ _ + (s.cost+cost)
        omega
    · rename_i q
      have whole : s.parting c n [] = none := by
        unfold Sym.parting Code.splitAt; rw [plain]; rfl
      rw [whole] at run
      dsimp only at run
      split at run <;> cases run
      next a b ha hb =>
      rcases q.total ρ with f | f
      · obtain ⟨σ,ag,wf,l,mem,ok,done⟩ := ih ha wf (s := s.assume (q.fact true))
          (assume_holds wf path f) pos img
          ⟨h.keep rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,h.gas,h.most,h.need⟩ asked
        exact ⟨σ,ag,wf,l,List.mem_append_left _ mem,ok,done⟩
      · obtain ⟨σ,ag,wf,l,mem,ok,done⟩ := ih hb wf (s := s.assume (q.fact false))
          (assume_holds wf path f) pos img
          ⟨h.keep rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,h.gas,h.most,h.need⟩ asked
        exact ⟨σ,ag,wf,l,List.mem_append_right _ mem,ok,done⟩
    · -- GAS
      split at run <;> try contradiction
      next ok =>
      have sound : step p = advance p 2 0
        ⟨p.cpu.pc+1,(p.env.gas-2) :: p.cpu.stack,p.cpu.memory⟩ p.journal := sound
      have size : p.cpu.stack.length = s.stack.length := by rw [h.stack,List.length_map]
      have gas := h.gas
      have most := h.most
      by_cases low : p.env.gas < 2
      · rw [advance,ite_eq_left (.inl low)] at sound
        have agree := ρ.with_agree pos 0
        obtain ⟨σ,ag,wf,l,mem,ok,le⟩ := exec_leaf run (wf.with (n := s.vars) (v := 0) (by decide))
          (have h := agree.holds ok.2 path; h) (Nat.succ_pos s.vars)
        refine ⟨σ,agree.trans ag (Nat.le_succ s.vars),wf,l,mem,ok,.short (halt sound j) ?_⟩
        rw [ag.frame]
        have le : max s.need (s.cost+2) ≤ l.state.need := le
        change ρ.frame.gas < _
        omega
      · have small : p.env.gas-2 < modulus :=
          Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.lt_of_le_of_lt h.most (Nat.lt_trans wf.gas (by decide)))
        rw [advance,ite_eq_right (by simp only [List.length_cons,size]; omega)] at sound
        have sound : step p = .next (next p 2
          ⟨p.cpu.pc+1,(p.env.gas-2) :: p.cpu.stack,p.cpu.memory⟩ p.journal) := sound
        have agree := ρ.with_agree pos (p.env.gas-2)
        have at' := agree.at_ ok.2 h.toAt
        have rep : Rep (ρ.with s.vars (p.env.gas-2)) s.reading
            (next p 2 ⟨p.cpu.pc+1,(p.env.gas-2) :: p.cpu.stack,p.cpu.memory⟩ p.journal) := by
          refine ⟨⟨regas at'.env _,congrArg (·+1) h.pc,?_,at'.mem,at'.ret,
            at'.links.same rfl rfl rfl rfl rfl rfl⟩,?_,?_,?_⟩
          · change _ :: p.cpu.stack = _ :: _
            rw [at'.stack]
            exact congrArg (· :: _) (ite_eq_left rfl).symm
          · change ρ.frame.gas ≤ p.env.gas-2 + (s.cost+2)
            omega
          · change p.env.gas-2 ≤ ρ.frame.gas
            omega
          · change s.cost+2 ≤ max s.need (s.cost+2)
            omega
        obtain ⟨σ,ag,wf,l,mem,ok,done⟩ := ih run (wf.with small)
          (have h := agree.holds ok.2 path; h) (Nat.succ_pos s.vars) (by exact img) rep
          (fun b m => asked b (Storage.hashed_next sound (by change p.env.gas-2 < p.env.gas; omega) b m))
        have le : s.vars ≤ s.reading.vars := Nat.le_succ s.vars
        exact ⟨σ,agree.trans ag le,wf,l,mem,ok,done.back sound⟩
    · obtain ⟨_,_,_,open_,_⟩ := symStep_call act
      rw [closed] at open_; contradiction
    · obtain ⟨_,_,_,_,_,_,_,open_,_⟩ := symStep_make act
      rw [closed] at open_; contradiction
    · obtain ⟨_,_,_,open_,_⟩ := symStep_aid act
      rw [closed] at open_; contradiction
    · obtain ⟨_,_,_,open_,_⟩ := symStep_dials (m := .copy ..) trivial act
      rw [closed] at open_; contradiction
    · -- an ordinary instruction
      rename_i cost guard t
      split at run <;> try contradiction
      next wide =>
      obtain ⟨paid,floor,cpu,k,act,pos',le,leg,at'⟩ := sound
      obtain ⟨σ,ag,wf',path',pos'',mono,cost_,need_,same,_⟩ :=
        tidy_step (s := s.charge cost guard t) wf path pos
      have gas := h.gas
      have most := h.most
      generalize (s.charge cost guard t).tidy = u at run path' pos'' mono cost_ need_ same
      have cost_ : u.cost = s.cost+cost := cost_
      have need_ : u.need = max s.need (s.cost+max cost guard) := need_
      by_cases low : p.env.gas < paid ∨ p.env.gas < floor
      · rw [advance,ite_eq_left (by omega)] at act
        obtain ⟨τ,ag',wf'',l,mem,ok,le'⟩ := exec_leaf run wf' path' pos''
        refine ⟨τ,ag.trans ag' mono,wf'',l,mem,ok,.short (halt act j) ?_⟩
        rw [ag'.frame,ag.frame]
        rw [need_] at le'
        omega
      · have width : cpu.stack.length ≤ 1024 := by
          have e := congrArg List.length at'.stack
          rw [List.length_map] at e
          exact e ▸ wide.1
        rw [advance,ite_eq_right (by omega)] at act
        have act : step p = .next (next p paid cpu k) := act
        have at' : At ρ (s.charge cost guard t) (next p paid cpu k) :=
          at'.keep rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        have rep : Rep σ u (next p paid cpu k) := by
          refine ⟨same _ at',?_,?_,?_⟩
          · rw [ag.frame,cost_]
            change ρ.frame.gas ≤ p.env.gas-paid + (s.cost+cost)
            omega
          · rw [ag.frame]
            change p.env.gas-paid ≤ ρ.frame.gas
            omega
          · omega
        have img' : c.For (Execution.image (next p paid cpu k)) := by
          rw [at'.image,← h.image]; exact img
        obtain ⟨τ,ag',wf'',l,mem,ok,done⟩ := ih run wf' path' pos'' img' rep
          (fun b m => by
            rw [ag.asked]
            exact asked b (Storage.hashed_next act (by change p.env.gas-paid < p.env.gas; omega) b m))
        exact ⟨τ,ag.trans ag' mono,wf'',l,mem,ok,done.back act⟩

/-- For code that calls nobody and has no loops. -/
theorem exec_sound {n : Nat} (closed : c.outside = none) (plain : c.cuts = []) (run : exec c n s = .ok ls) (wf : ρ.WF) (path : s.holds ρ)
    (pos : 0 < s.vars) (img : c.For (Execution.image p)) (h : Rep ρ s p) (j : Journal)
    (asked : ∀ b ∈ Storage.hashed j p, b ∈ ρ.asked) :
    Covers ρ s.vars j p ls := walk_sound closed plain run wf path pos img h j asked

end Hence.Core.Exec
