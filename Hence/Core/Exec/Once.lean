import Hence.Core.Exec.Check
import Hence.Core.Exec.Crowded

/-! Conditions of a function that several methods call.

Every caller follows the function on a path of its own, so gas, reverts and the
place where it goes on are seen as in any other code. But what is owed at a loop
or a join inside the function is the same for all of them: the callers only put
other words in the place of the arguments. So the function is followed once with
variables as arguments, and its conditions are proved there. A caller then only
shows that its condition is an instance. Which words it puts in is a proposal
that `Leaf.follows` checks. -/
namespace Hence.Core
open EVM

namespace Exec

/-- The word for a variable. The list of a hash is none. -/
def pick (ws : List W) (i : Nat) : W :=
  match ws[i]? with
  | none | some (.cons ..) => .lit 0
  | some w => w

/-- One counter numbers variables, replies and epochs, so a call of the function
is the call of the caller whose variable stands in its place. No variable has the
number 0. In its place stands the epoch in which the caller enters the function. -/
def turn (ws : List W) (i : Nat) : Nat :=
  match ws[i]? with
  | some (.var j) => j
  | _ => 0

def Buf.put (ws : List W) : Buf → Buf
  | .reply i => .reply (turn ws i)
  | b => b

/-- The balance of the first epoch keeps its place, since it is the one that contains the value of the call. -/
def purse (ws : List W) : Nat → Nat
  | 0 => 0
  | e+1 => turn ws (e+1)

/-- `ws` lists the words that stand for the variables. -/
def W.put (ws : List W) : W → W
  | .var i => pick ws i
  | .un o a => .un o (a.put ws)
  | .bin o a b => .bin o (a.put ws) (b.put ws)
  | .addmod a b m => .addmod (a.put ws) (b.put ws) (m.put ws)
  | .mulmod a b m => .mulmod (a.put ws) (b.put ws) (m.put ws)
  | .ite c a b => .ite (c.put ws) (a.put ws) (b.put ws)
  | .bal e => .bal (purse ws e)
  | .codeSize e k => .codeSize (purse ws e) (k.put ws)
  | .size b => .size (b.put ws)
  | .word b off => .word (b.put ws) off
  | .sel e k => .sel (turn ws e) (k.put ws)
  | .tsel e k => .tsel (turn ws e) (k.put ws)
  | .fetch b k => .fetch (b.put ws) (k.put ws)
  | .hash a => .hash (a.put ws)
  | .cons a b => .cons (a.put ws) (b.put ws)
  | w => w

/-- What the execution makes of a term on this path. The function was followed for any arguments, but its caller may know
that a test comes out as 1 or 0, and then it goes on with that number. -/
def W.fold (path : List Fact) : W → W
  | .un o a => (mkUn o (a.fold path)).resolve path
  | .bin o a b => (mkBin o (a.fold path) (b.fold path)).resolve path
  | w => w

/-- `x` is the term `w` or a name for it. -/
def W.stands (path : List Fact) (x w : W) : Bool :=
  x = w || match x with
    | .var j => .name j w ∈ path
    | _ => false

/-- The path fulfils a fact about the variables, once the words are in their place. -/
def Fact.follows (path : List Fact) (ws : List W) : Fact → Bool
  | .test w b => .test (w.put ws) b ∈ path || (w.put ws).decided path = some b || .test ((w.put ws).fold path) b ∈ path
  | .name i w => (pick ws i).stands path (w.put ws) || (pick ws i).stands path ((w.put ws).fold path)
  | .readOnly b => .readOnly b ∈ path
  | .law l args => .law l (args.map (W.put ws)) ∈ path
  | .blank => turn ws 0 = 0 && .blank ∈ path

/-- Two arrivals owe the same. The places at the head may differ, since only the values count. -/
def Owed.follows (ws : List W) : Owed → Owed → Bool
  | .start c now, .start d now' => c.law = d.law && c.rank = d.rank && c.bound = d.bound && now' = now.map (W.put ws)
  | .round c now old _, .round d now' old' _ =>
    c.law = d.law && c.rank = d.rank && now' = now.map (W.put ws) && old' = old.map (W.put ws)
  | _, _ => false

/-- `l` is an instance of `g`. -/
def Leaf.follows (l g : Leaf) (ws : List W) : Bool :=
  g.state.path.all (Fact.follows l.state.path ws) &&
  match g.owed, l.owed with
  | some a, some b => a.follows ws b
  | _, _ => false

/-- What is owed at the end of a path holds whoever takes the path. -/
def Leaf.Always (l : Leaf) : Prop :=
  ∀ [Hash] (σ : Val), σ.WF → l.state.holds σ → match l.owed with
    | some g => g.holds σ
    | none => True

section
variable [H : Hash] {σ : Val} {ws : List W}

/-- What the function sees in its epoch `e`. The time is read in the first epoch, whatever happens later. -/
def Val.epoch (ws : List W) (σ : Val) (e : Nat) : Journal :=
  let j := σ.world (turn ws e)
  {j with ledger := {j.ledger with
    balance := (σ.world (purse ws e)).ledger.balance
    code := (σ.world (purse ws e)).ledger.code
    state := {j.ledger.state with timestamp := σ.base.ledger.state.timestamp}}}

/-- The variables take the values of the words, and each call the reply and the epoch of its counterpart. -/
def Val.put (ws : List W) (σ : Val) : Val :=
  {σ with var := fun i => (pick ws i).den σ, reply := fun i => σ.reply (turn ws i), world := σ.epoch ws}

theorem Buf.put_buf (b : Buf) : σ.buf (b.put ws) = (σ.put ws).buf b := by cases b <;> rfl

theorem Val.put_time : (σ.put ws).base.ledger.state.timestamp = σ.base.ledger.state.timestamp := rfl
theorem Val.put_store (e : Nat) : (σ.put ws).store e = σ.store (turn ws e) := rfl
theorem Val.put_tstore (e : Nat) : (σ.put ws).tstore e = σ.tstore (turn ws e) := rfl
theorem Val.put_balance (e : Nat) : (σ.put ws).balance e = σ.balance (purse ws e) := rfl
theorem Val.put_codeSize (e a : Nat) : (σ.put ws).codeSize e a = σ.codeSize (purse ws e) a := rfl

theorem Val.put_frame : (σ.put ws).frame = σ.frame := rfl
theorem Val.put_var (i : Nat) : (σ.put ws).var i = (pick ws i).den σ := rfl

theorem W.put_both (t : W) : (t.put ws).den σ = t.den (σ.put ws) ∧ (t.put ws).bytes σ = t.bytes (σ.put ws) := by
  induction t with
  | var i =>
    refine ⟨by simp only [W.put,W.den,Val.put_var],?_⟩
    simp only [W.put,W.bytes]
    unfold pick
    split
    · simp only [W.bytes]
    · simp only [W.bytes]
    · next w no _ => cases w <;> first | simp only [W.bytes]; done | exact absurd rfl (no _ _)
  | cons _ _ ha hb => exact ⟨by simp only [W.put,W.den],by simp only [W.put,W.bytes,ha.1,hb.2]⟩
  | lit | nil | caller | self | value | time | bal =>
    constructor <;> simp only [W.put,W.den,W.bytes,Val.put_frame,Val.put_time,Val.put_balance]
  | size b | word b => constructor <;> simp only [W.put,W.den,W.bytes,b.put_buf]
  | un _ _ ih | sel _ _ ih | tsel _ _ ih | hash _ ih | codeSize _ _ ih =>
    constructor <;> simp only [W.put,W.den,W.bytes,ih.1,ih.2,Val.put_store,Val.put_tstore,Val.put_codeSize]
  | bin _ _ _ ha hb => constructor <;> simp only [W.put,W.den,W.bytes,ha.1,hb.1]
  | addmod _ _ _ ha hb hm | mulmod _ _ _ ha hb hm | ite _ _ _ ha hb hm => constructor <;> simp only [W.put,W.den,W.bytes,ha.1,hb.1,hm.1]
  | fetch b _ ih =>
    exact ⟨by simp only [W.put,W.den,ih.1,b.put_buf],by rw [W.put,W.bytes,W.bytes] <;> (intros; contradiction)⟩

theorem W.put_den (t : W) : (t.put ws).den σ = t.den (σ.put ws) := t.put_both.1

theorem W.put_all (ts : List W) : (ts.map (W.put ws)).map (W.den σ) = ts.map (W.den (σ.put ws)) := by
  rw [List.map_map]; exact List.map_congr_left fun t _ => t.put_den

theorem Val.WF.put (wf : σ.WF) : (σ.put ws).WF :=
  ⟨wf.gas,wf.value,wf.paid,fun b => b.put_buf (σ := σ) ▸ wf.size _,wf.short,fun _ => wf.heard _,fun _ => W.den_lt wf _,fun _ => wf.store _,fun _ => wf.tstore _,
    fun _ => wf.rich _⟩

theorem W.fold_den (wf : σ.WF) {path : List Fact} (holds : ∀ f ∈ path, f.holds σ) (w : W) : (w.fold path).den σ = w.den σ := by
  induction w with
  | un o a ih => rw [fold,resolve_den (s := {path}) wf holds,mkUn_den,ih,den]
  | bin o a b ha hb => rw [fold,resolve_den (s := {path}) wf holds,mkBin_den,ha,hb,den]
  | _ => rfl

theorem W.stands_den {path : List Fact} (holds : ∀ f ∈ path, f.holds σ) {x w : W} (h : x.stands path w = true) :
    x.den σ = w.den σ := by
  rcases Bool.or_eq_true _ _ ▸ h with h | h
  · rw [of_decide_eq_true h]
  · split at h
    · exact holds _ (of_decide_eq_true h)
    · contradiction

theorem Fact.follows_holds (wf : σ.WF) {path : List Fact} (holds : ∀ f ∈ path, f.holds σ) {f : Fact}
    (h : f.follows path ws = true) : f.holds (σ.put ws) := by
  cases f with
  | test w b =>
    have here : (Fact.test (w.put ws) b).holds σ := by
      simp only [follows,Bool.or_eq_true,decide_eq_true_eq] at h
      rcases h with (h | h) | h
      · exact holds _ h
      · exact W.decided_den wf holds h
      · have := holds _ h
        cases b <;> (simp only [Fact.holds,W.fold_den wf holds] at this ⊢; exact this)
    cases b <;> (simp only [Fact.holds,W.put_den] at here ⊢; exact here)
  | name i w =>
    change (pick ws i).den σ = w.den (σ.put ws)
    rw [← W.put_den]
    rcases Bool.or_eq_true _ _ ▸ h with h | h
    · exact W.stands_den holds h
    · rw [W.stands_den holds h,W.fold_den wf holds]
  | readOnly b => exact holds (.readOnly b) (of_decide_eq_true h)
  | law l args =>
    have here := holds _ (of_decide_eq_true h)
    simp only [Fact.holds,W.put_all] at here ⊢
    exact here
  | blank =>
    intro k
    simp only [follows,Bool.and_eq_true,decide_eq_true_eq] at h
    rw [Val.put_store,h.1]
    exact holds .blank h.2 k

theorem Owed.follows_holds {g o : Owed} (h : g.follows ws o = true) (holds : g.holds (σ.put ws)) : o.holds σ := by
  cases g <;> cases o <;> simp only [follows,Bool.and_eq_true,decide_eq_true_eq,Bool.false_eq_true] at h
  · obtain ⟨⟨⟨l,r⟩,b⟩,rfl⟩ := h
    simp only [Owed.holds,W.put_all,← l,← r,← b] at holds ⊢
    exact holds
  · obtain ⟨⟨⟨l,r⟩,rfl⟩,rfl⟩ := h
    simp only [Owed.holds,W.put_all,← l,← r] at holds ⊢
    exact holds

omit H in
/-- The words stand for the arguments of the function, so its condition says the same about them. -/
theorem Leaf.Always.instance {l g : Leaf} (always : g.Always) (h : l.follows g ws = true) : l.Always := by
  intro H σ wf path
  unfold follows at h
  simp only [Bool.and_eq_true,List.all_eq_true] at h
  have here := always (σ.put ws) wf.put fun f m => Fact.follows_holds wf path (h.1 f m)
  revert here
  have same := h.2
  split at same
  · next a b ea eb => rw [ea,eb]; exact Owed.follows_holds same
  · contradiction

end

/-! ### Finding the words

Nothing here has to be right, since `Leaf.follows` checks the result. -/

abbrev Guess := StateT (Array (Option W)) Option Unit

/-- The variable `i` stands for the word `w`. -/
def learn (i : Nat) (w : W) : Guess := do
  match (← get)[i]?.join with
  | some v => guard (v = w)
  | none => modify (·.setIfInBounds i (some w))

/-- Call `i` of the function is call `j` of the caller. -/
def number (i j : Nat) : Guess := learn i (.var j)

/-- The words that turn the first term into the second. -/
def W.guess : W → W → Guess
  | .var i, w => learn i w
  | .un o a, .un p b => do guard (o = p); a.guess b
  | .bin o a b, .bin p c d => do guard (o = p); a.guess c; b.guess d
  | .addmod a b m, .addmod c d n | .mulmod a b m, .mulmod c d n | .ite a b m, .ite c d n => do a.guess c; b.guess d; m.guess n
  | .sel e k, .sel f l | .tsel e k, .tsel f l => do number e f; k.guess l
  | .bal 0, .bal 0 => pure ()
  | .codeSize 0 k, .codeSize 0 l => k.guess l
  | .codeSize (e+1) k, .codeSize f l => do number e f; k.guess l
  | .bal (e+1), .bal f | .size (.reply e), .size (.reply f) => number e f
  | .word (.reply e) m, .word (.reply f) n => do guard (m = n); number e f
  | .hash a, .hash b => a.guess b
  | .cons a b, .cons c d => do a.guess c; b.guess d
  | a, b => guard (a = b)

def guessAll (xs ys : List W) : Guess := do
  guard (xs.length = ys.length)
  for (x,y) in xs.zip ys do x.guess y

def Fact.guess : Fact → Fact → Guess
  | .test v a, .test w b => do guard (a = b); v.guess w
  | .name i v, .name j w => do number i j; v.guess w
  | .law l xs, .law m ys => do guard (l = m); guessAll xs ys
  | _, _ => failure

/-- A test of a word that is only a name. It fits every test of the caller, so it says nothing about the word. -/
def Fact.vague : Fact → Bool
  | .test (.var _) _ => true
  | _ => false

/-- What the variables of `g` may stand for in `l`. Both paths come from the same code, so their facts
stand in the same order, and the first one that fits is taken. What a word is comes before the tests of it. A caller
that knows more may have no name for a word, since its value is known there. The word is then what the caller makes of it. -/
def Leaf.words (l g : Leaf) : Option (List W) := do
  let start := Array.replicate g.state.vars none
  let (_,found) ← (match g.owed, l.owed with
    | some (.start _ a), some (.start _ b) => guessAll a b
    | some (.round _ a c _), some (.round _ b d _) => do guessAll a b; guessAll c d
    | _, _ => failure).run start
  let step := fun (known : Array (Option W)) (f : Fact) =>
    (l.state.path.findSome? fun x => ((f.guess x).run known).map (·.2)).getD known
  let words := fun (known : Array (Option W)) => known.toList.map (·.getD (.lit 0))
  let fill := fun (f : Fact) (known : Array (Option W)) => match f with
    | .name i w =>
      if (known[i]?.join).isSome then known else
      let t := (w.put (words known)).fold l.state.path
      -- Another term is not put in: the next words would contain it, and each of them would be longer.
      known.setIfInBounds i <| match t with
        | .lit _ => some t
        | _ => l.state.path.findSome? fun | .name j u => if u = t then some (.var j) else none | _ => none
    | _ => known
  let (last,first) := g.state.path.partition Fact.vague
  return words (last.foldl step (g.state.path.foldr fill (first.foldl step found)))

/-- The words that make `l` an instance of `g`. -/
def Leaf.guess (l g : Leaf) : Option (List W) := do
  let ws ← l.words g
  if l.follows g ws then some ws else none

/-- A function of the code: where it begins, the number of its arguments and the heads and joins
that are its own. -/
structure Routine where
  name : String
  entry : Nat
  arity : Nat
  cuts : List Nat
  deriving Repr, Inhabited

/-- What the function owes whatever its arguments are. The return address is the place `back`. -/
def Routine.owes (r : Routine) (c : Code) (back fuel : Nat) : List Leaf :=
  match listed c fuel {pc := r.entry, stack := .lit back :: (List.range r.arity).map (.var <| · + 1), vars := r.arity+1} with
  | .ok ls => ls.filter fun l => l.loops && r.cuts.contains l.state.pc
  | .error _ => []

/-- Whether the function says right behind its entry what it takes for granted about its arguments. -/
def Routine.told (r : Routine) (c : Code) : Bool := c.cuts.any (·.pc == r.entry+1)

/-- A place that ends the path, so that a function can return to it. -/
def Code.dead (c : Code) : Option Nat :=
  (List.range c.bytes.size).find? fun i => c.jumps i && c.bytes[i+1]? = some 0x5f && c.bytes[i+2]? = some 0x5f &&
    c.bytes[i+3]? = some 0xfd

/-- What a path owes by its words alone, it owes in every method. -/
theorem Condition.once {P : Package} {w : Way} {l : Leaf} {L : Lowered} (always : l.Always)
    (loops : l.loops = true) : Condition P w l (.table L) := by
  unfold Leaf.loops at loops
  unfold Condition Tabled
  dsimp only
  split
  · next e => rw [e] at loops; contradiction
  · next g no e =>
    intro H σ s wf _ path _ _
    have := always σ wf path
    rw [e] at this
    exact this
  · next e => rw [e] at loops; contradiction

/-! ### What is no instance -/

section
/-- A path that knows `w < 9` and owes `v < n`. -/
private def small (w v : W) (n : Nat) : Leaf :=
  ⟨{path := [.test (.bin .lt w (.lit 9)) true]},.fault,.parts [],
    some (.start
      {pc := 0, vars := [], args := [], law := .rel .lt (.arg 0) (.lit n), rank := .num (.lit 0), bound := 0, price := 0} [v])⟩

private def words : List W := [.lit 0,.word .data 4]

example : (small (.word .data 4) (.word .data 4) 9).follows (small (.var 1) (.var 1) 9) words = true := by native_decide
-- it owes more
example : (small (.word .data 4) (.word .data 4) 8).follows (small (.var 1) (.var 1) 9) words = false := by native_decide
-- it speaks about another word
example : (small (.word .data 4) (.word .data 36) 9).follows (small (.var 1) (.var 1) 9) words = false := by native_decide
-- the calls have other numbers
example : (small (.word (.reply 7) 0) (.sel 7 (.lit 1)) 9).follows (small (.word (.reply 1) 0) (.sel 1 (.lit 1)) 9)
    [.lit 0,.var 7] = true := by native_decide
-- it reads the storage before the call and not after it
example : (small (.word (.reply 7) 0) (.sel 0 (.lit 1)) 9).follows (small (.word (.reply 1) 0) (.sel 1 (.lit 1)) 9)
    [.lit 0,.var 7] = false := by native_decide
-- the balance after a call is not the one that contains the value of the call
example : (small (.bal 7) (.bal 7) 9).follows (small (.bal 0) (.bal 0) 9) [.var 7] = false := by native_decide
-- it knows less
example : (small (.word .data 36) (.word .data 4) 9).follows (small (.var 1) (.var 1) 9) words = false := by native_decide
end

end Exec
end Hence.Core
