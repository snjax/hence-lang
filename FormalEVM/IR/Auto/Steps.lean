import FormalEVM.IR.Auto.Spec
import FormalEVM.IR.WordReturn

namespace FormalEVM.IR.Auto
open EVM

variable {c : Bytes} {i : Input} {e : Storage.Env} {s t : Storage.State}
  {cap pc k x : Nat} {xs : List Nat} {f : Frame}

/-- One checked step, including the immediate, stack effect and gas. -/
theorem tick (p : Reached c i e s cap f t) (g next : Nat) (ys : List Nat)
    (h : step c i f = .next g ⟨next,ys,[]⟩) (limit : 0 < g ∧ ys.length ≤ 1024) :
    Reached c i e s (cap+(g+0)) ⟨next,ys,[]⟩ t :=
  p.fixed (Storage.Path.ofPure (.cons h limit (.refl _)))

/-- Certify MOD once on an abstract stack to avoid reducing the open
    remainder through subsequent conditionals during kernel conversion. -/
theorem tickMod (p : Reached c i e s cap ⟨pc,x::k::xs,[]⟩ t)
    (op : (c[pc]?.getD 0).toNat = 0x06) (nonzero : k ≠ 0) (room : xs.length ≤ 1023) :
    Reached c i e s (cap+(5+0)) ⟨pc+1,(x%k)::xs,[]⟩ t := by
  apply tick p
  · unfold step
    dsimp only
    rw [op]
    simp [nonzero]
  · simp; omega

theorem exactMod (x d : Nat) : x % d = 0 ↔ (x/d)*d = x := by
  have h := Nat.mod_add_div x d
  rw [Nat.mul_comm]
  omega

/-- Keep a coefficient abstract while executing the symbolic DSL. Reducing
    `Nat.mul` on a known right argument can otherwise unroll a large natural
    in the kernel. The equality exposes the exact same value after evaluation. -/
opaque coefficient (n : Nat) : { k : Nat // k = n } := ⟨n,rfl⟩

theorem coefficient_eq (n : Nat) : (coefficient n).1 = n := (coefficient n).2

/-- The coefficient stays on the left once it is concrete. -/
theorem literalProduct (x : DSL.Expr) (n : Nat) (c : DSL.Context) :
    DSL.Expr.eval (.mul x (.lit n)) c = (do return n * (← x.eval c)) := by
  simp only [DSL.Expr.eval, bind, pure, Option.bind]
  cases x.eval c <;> simp [Nat.mul_comm]

/-- Normalize just the witness for MUL. The bytecode still consumes x then k. -/
theorem mulRight (p : Reached c i e s cap ⟨pc,x::k::xs,[]⟩ t)
    (op : (c[pc]?.getD 0).toNat = 0x02) (room : xs.length ≤ 1023) :
    Reached c i e s (cap+(5+0)) ⟨pc+1,((k*x)%modulus)::xs,[]⟩ t := by
  apply tick p
  · rw [Nat.mul_comm k x]
    unfold step
    dsimp only
    rw [op]
    rfl
  · simp; omega

theorem branch (p : Reached c i e s cap ⟨pc,k::x::xs,[]⟩ t)
    (op : (c[pc]?.getD 0).toNat = 0x57) (dst : k ∈ jumpdests c) (lim : xs.length ≤ 1022) :
    (x = 0 ∧ Reached c i e s (cap+10) ⟨pc+1,xs,[]⟩ t) ∨
    (x ≠ 0 ∧ Reached c i e s (cap+10) ⟨k,xs,[]⟩ t) := by
  have q := tick p 10 (if x = 0 then pc+1 else k) xs
    (Proof.Steps.conditional op dst) (by omega)
  by_cases h : x = 0
  · rw [ite_eq_left h] at q
    exact .inl ⟨h,q⟩
  rw [ite_eq_right h] at q
  exact .inr ⟨h,q⟩

private theorem replyWord {gas endPC : Nat}
    (p : Reached c i e s cap ⟨pc,x::xs,[]⟩ t)
    (a : (c[pc]?.getD 0).toNat = 0x5f)
    (b : (c[pc+1]?.getD 0).toNat = 0x52)
    (g : (c[endPC]?.getD 0).toNat = 0xf3)
    (tail : Path c i ⟨pc+2,xs,write 32 x⟩ gas ⟨endPC,0::32::xs,write 32 x⟩)
    (room : xs.length ≤ 1022) : Finished c i e s (cap+(8+gas)) false (write 32 x) t := by
  have h := tick p 2 (pc+1) (0::x::xs) (by simp only [step,a]) (by simp; omega)
  have w : Storage.Plain c i e ⟨pc+1,0::x::xs,[]⟩ t 6 ⟨pc+2,xs,write 32 x⟩ t :=
    Storage.one (Storage.mstore b rfl rfl (by simp [put,slice])) (by simp; omega)
  refine ((h.fixed w).fixed (Storage.Path.ofPure tail)).halt (Storage.step_halt ?_) (by omega)
  simp only [step,g]
  change Action.halt (expand (write 32 x) 0 32) false (write 32 x) = _
  simp [expand,memCost,words]

/-- Cached values below the return word need no POPs at a terminal. -/
theorem answer (p : Reached c i e s cap ⟨pc,x::xs,[]⟩ t) (op : wordReturn c pc = true)
    (room : xs.length ≤ 1022) : Finished c i e s (cap+13) false (write 32 x) t := by
  simp only [wordReturn,Region.sees,Bool.and_eq_true,decide_eq_true_eq] at op
  obtain ⟨a,b,⟨d,v⟩,f,g,_⟩ := op
  refine replyWord (gas := 5) (endPC := pc+5) p a b g ?_ room
  refine Path.first (Proof.Steps.push1 d v) (by simp;omega) ?_
  refine .cons (g := 2) ?_ (by simp;omega) (.refl _)
  simp only [step,f]

def sizedReturn (c : Bytes) (pc : Nat) :=
  Region.sees c pc [.op 0x5f,.op 0x52,.op 0x59,.op 0x5f,.op 0xf3]

/-- MSIZE returns exactly 32 after writing a word into initially empty memory. -/
theorem answerSized (p : Reached c i e s cap ⟨pc,x::xs,[]⟩ t) (op : sizedReturn c pc = true)
    (room : xs.length ≤ 1022) : Finished c i e s (cap+12) false (write 32 x) t := by
  simp only [sizedReturn,Region.sees,Bool.and_eq_true,decide_eq_true_eq] at op
  obtain ⟨a,b,d,f,g,_⟩ := op
  refine replyWord (gas := 4) (endPC := pc+4) p a b g ?_ room
  refine Path.first (g := 2) (b := ⟨pc+3,32::xs,write 32 x⟩) ?_ (by simp;omega) ?_
  · simp only [step,d]
    simp [words]
  refine .cons (g := 2) ?_ (by simp;omega) (.refl _)
  simp only [step,f]

theorem uintArg (i : Input) (n : Nat) : read 32 (i.data.drop n) < 2^256 :=
  read_lt 32 _

theorem subWord {a b : Nat} (h : b ≤ a) (ha : a < modulus) :
    (a+modulus-b)%modulus = a-b := by
  rw [show a+modulus-b = a-b+modulus by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

theorem uintOnly (m : DSL.Method) (h : ∀ ty ∈ m.inputs, ty = .uint) (i : Input) :
    m.toSignature.accepts (StaticABI.args m i) = true := by
  simp only [DSL.Signature.accepts,StaticABI.args,List.length_map,List.length_range,
    beq_self_eq_true,Bool.true_and,List.all_eq_true]
  rintro ⟨ty,n⟩ mem
  obtain ⟨first,second⟩ := List.of_mem_zip mem
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp second
  rw [h _ first]
  exact decide_eq_true (uintArg _ _)

-- Simplify branch conditions before expanding the next DSL frame.
theorem ltYes {x y : Nat} (h : x < y) : (x < y) = True := eq_true h
theorem ltNo {x y : Nat} (h : y ≤ x) : (x < y) = False := eq_false (Nat.not_lt.mpr h)
theorem leYes {x y : Nat} (h : x ≤ y) : (x ≤ y) = True := eq_true h
theorem leNo {x y : Nat} (h : y < x) : (x ≤ y) = False := eq_false (Nat.not_le.mpr h)

theorem touchValid (h : t.Valid) : (t.touch k).Valid := h

def Meets (m : DSL.Method) (ctx : DSL.Context) (d : DSL.Contract)
    (a b : DSL.State) (r : DSL.Result) (entries : List Occurrence := []) :=
  match m.execute ctx [] with
  | none => False
  | some plan => plan.result = r ∧ Visible d r plan.trace entries ∧ plan.realizes d a b

theorem complete {d l m r entries} (good : Good d l s) (settled : Settles c i e s m r t d.errors entries)
    (preserved : Preserves l s t) (valid : t.Valid)
    (refinePlan : Meets m (context l s e m i) d (state l s) (state l t) r entries) :
    Refines d l c m i e s t r := by
  unfold Meets at refinePlan
  unfold Refines
  split
  · rename_i h
    rw [h] at refinePlan
    contradiction
  next p h =>
    rw [h] at refinePlan
    obtain ⟨a,b,ok⟩ := refinePlan
    refine ⟨entries,a,b,ok,⟨valid,?_⟩,settled,preserved⟩
    unfold DSL.Plan.realizes at ok
    split at ok
    · exact ok ▸ good.2
    · exact ok.2

theorem combine {d l m r args entries} (good : Good d l s)
    (settled : Settles c i e s m r t d.errors entries) (inputs : StaticABI.args m i = args)
    (result : t.Valid ∧ Meets m
      {args, sender := e.caller, read := state l s, static := e.static}
      d (state l s) (state l t) r entries)
    (preserved : Preserves l s t) :
    ∃ t' r', Refines d l c m i e s t' r' := by
  cases inputs
  exact ⟨t,r,complete good settled preserved result.1 result.2⟩

theorem absentState {l : Layout} (plain : banks l = []) (k : DSL.Key)
    (absent : ∀ x ∈ l.map Prod.fst, k ≠ DSL.Key.scalar x) : state l t k = 0 := by
  cases k with
  | scalar x =>
    have no : x ∉ l.map Prod.fst := fun h => absent _ h rfl
    clear absent plain
    induction l with
    | nil => rfl
    | cons p ps ih =>
      obtain ⟨n,v⟩ := p
      simp only [List.map_cons, List.mem_cons, not_or] at no
      have h : (x == n) = false := by simpa using (show x ≠ n from no.1)
      simpa [state,List.lookup,h] using ih no.2
  | field _ _ => simp [state, plain]
  | relation _ _ _ => rfl
theorem namedEquations {l : Layout} {writes : List DSL.Update} {a : DSL.State}
    (plain : banks l = [])
    (declared : ∀ w ∈ writes, ∃ x ∈ l.map Prod.fst, w.target = .scalar x)
    (outside : ∀ k, (∀ x ∈ l.map Prod.fst, k ≠ DSL.Key.scalar x) → a k = 0)
    (inside : ∀ x ∈ l.map Prod.fst,
      (DSL.equation (.scalar x) writes).holds (a (.scalar x)) (state l t (.scalar x))) :
    DSL.Equations writes a (state l t) := by
  intro k
  by_cases has : ∃ x ∈ l.map Prod.fst, k = DSL.Key.scalar x
  · obtain ⟨x,h,rfl⟩ := has
    exact inside x h
  have absent : ∀ x ∈ l.map Prod.fst, k ≠ DSL.Key.scalar x := fun x hx e => has ⟨x,hx,e⟩
  have none : ∀ u ∈ writes, u.target ≠ k := by
    intro w h eq
    obtain ⟨x,mem,a⟩ := declared w h
    exact absent x mem (eq.symm.trans a)
  rw [DSL.equation_untouched none,outside k absent]
  simp only [DSL.Equation.holds,Nat.zero_le,true_and,Nat.add_zero]
  exact absentState plain _ absent

end FormalEVM.IR.Auto
