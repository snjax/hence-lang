import Hence.EVM.Storage

namespace Hence.EVM.TailCheck

abbrev Stack := List (Option Nat)

def Fits (xs : Stack) (ys : List Nat) := ∀ i n : Nat, xs[i]? = some (some n) → ys[i]? = some n

theorem Fits.drop {xs : Stack} {ys : List Nat} (h : Fits xs ys) (n : Nat) :
    Fits (xs.drop n) (ys.drop n) := by
  intro i x p
  rw [List.getElem?_drop] at p ⊢
  exact h _ _ p

theorem Fits.unknown {xs : Stack} {ys : List Nat} (h : Fits xs ys) (n : Nat) :
    Fits (none :: xs) (n :: ys) := by
  rintro (_|i) x p
  · simp at p
  exact h i x p

private def extraWith {α : Type} (bad : α) (op : Nat) (xs : Stack) (cont : Stack → α) : α :=
  match op with
  | 0x30 | 0x3d | 0x42 | 0x47 | 0x5a => cont (none::xs)
  | 0x31 | 0x3b | 0x5c => cont (none::xs.drop 1)
  | 0x3e | 0x5e => cont (xs.drop 3)
  | 0x5d => cont (xs.drop 2)
  | 0xf1 => cont (none::xs.drop 7)
  | 0xfa => cont (none::xs.drop 6)
  | _ => bad

def extra := extraWith false

private def atIndex (xs : Stack) (k : Nat) := xs[k]?.getD none

private def knownWith {α : Type} (bad : α) (xs : Stack) (cont : Nat → α) : α :=
  match xs[0]? with
  | some (some x) => cont x
  | _ => bad

private def known := knownWith false

/- Every accepted instruction must account for the effect on the *entire*
   abstract stack. A word consumed by a jump or calldata load must be known.
   Literal PUSH data and SWAP/DUP preserve constants, arithmetic forgets them.
   No assumption of a valid stack is needed for any certificate.

   The Boolean checker and the worklist generator share this transfer
   function. The latter collects both successors of a conditional. -/
def forward {α : Type} (status : Bool → α) (both : α → (Unit → α) → α)
    (immediate : Unit → Bytes) (size pc op : Nat) (xs : Stack) (cont : Nat → Stack → α) : α :=
  let go := cont (pc+1)
  if 0 < width op then
    cont (pc+1+width op) (some (read (width op) (immediate ())) :: xs)
  else if 0x80 ≤ op ∧ op ≤ 0x8f then
    go (atIndex xs (op-0x80) :: xs)
  else if 0x90 ≤ op ∧ op ≤ 0x9f then
    let k := op-0x8f
    go ((xs.set 0 (atIndex xs k)).set k (atIndex xs 0))
  else if 0xa0 ≤ op ∧ op ≤ 0xa4 then
    go (xs.drop (2+(op-0xa0)))
  else match op with
  | 0x00 | 0xf3 | 0xfd | 0xfe => status true
  | 0x01 | 0x02 | 0x03 | 0x04 | 0x06 | 0x10 | 0x11 | 0x12 | 0x13 | 0x14
  | 0x16 | 0x17 | 0x18 | 0x1a | 0x1b | 0x1c | 0x20 => go (none :: xs.drop 2)
  | 0x09 => go (none :: xs.drop 3)
  | 0x15 | 0x19 | 0x51 | 0x54 => go (none :: xs.drop 1)
  | 0x33 | 0x34 | 0x38 | 0x58 | 0x59 => go (none :: xs)
  | 0x35 => knownWith (status false) xs (fun x =>
      both (status (decide (x+32 ≤ size))) (fun _ => go (none :: xs.drop 1)))
  | 0x39 => go (xs.drop 3)
  | 0x50 => go (xs.drop 1)
  | 0x52 | 0x55 => go (xs.drop 2)
  | 0x56 => knownWith (status false) xs (fun x => cont x (xs.drop 1))
  | 0x57 => knownWith (status false) xs (fun x => both (cont x (xs.drop 2)) (fun _ => go (xs.drop 2)))
  | 0x5b => go xs
  | 0x5f => go (some 0 :: xs)
  | _ => extraWith (status false) op xs go

def successors {α : Type} (status : Bool → α) (both : α → (Unit → α) → α)
    (code : Bytes) (size pc op : Nat) (xs : Stack) (cont : Nat → Stack → α) : α :=
  forward status both (fun _ => code.drop (pc+1)) size pc op xs cont

def branch := successors id (fun x y => x && y ())

/-- Check all continuations of a method body, starting *after* ABI length
    checks. Exhausted fuel and unknown destinations both fail closed. -/
def check (code : Bytes) (size : Nat) : Nat → Nat → Stack → Bool
  | 0, _, _ => false
  | fuel+1, pc, xs =>
    branch code size pc (code[pc]?.getD 0).toNat xs (check code size fuel)

variable {code : Bytes} {size fuel : Nat} {xs : Stack} {i : Input} {e : Storage.Env}
  {f b : Frame} {s t : Storage.State} {cost guard : Nat}

private theorem known_ok {x : Nat} {ys : List Nat} {cont : Nat → Bool}
    (fit : Fits xs (x::ys)) (ok : known xs cont = true) : cont x = true := by
  unfold known knownWith at ok
  split at ok <;> try contradiction
  rename_i z h
  have eq := fit 0 z h
  simp only [List.getElem?_cons_zero, Option.some.injEq] at eq
  exact eq.symm ▸ ok

abbrev accepts (code : Bytes) (size : Nat) (pc : Nat) (xs : Stack)
    (k : Nat → Stack → Bool) := branch code size pc (code[pc]?.getD 0).toNat xs k

variable {k : Nat → Stack → Bool}

theorem safeBranch (ok : accepts code size f.pc xs k = true) (fit : Fits xs f.stack) :
    (code[f.pc]?.getD 0).toNat ≠ 0x36 ∧ (code[f.pc]?.getD 0).toNat ≠ 0x37 ∧
    (∀ x ys, (code[f.pc]?.getD 0).toNat = 0x35 → f.stack = x::ys → x + 32 ≤ size) := by
  unfold accepts at ok
  refine ⟨fun h => ?_,fun h => ?_,?_⟩
  · rw [h] at ok; exact Bool.noConfusion (show false = true from ok)
  · rw [h] at ok; exact Bool.noConfusion (show false = true from ok)
  intro x ys h stk
  rw [h] at ok
  rw [stk] at fit
  change known xs (fun n => decide (n+32 ≤ size) &&
    k (f.pc+1) (none :: xs.drop 1)) = true at ok
  exact of_decide_eq_true (Bool.and_eq_true_iff.mp (known_ok fit ok)).1

theorem otherBranch (ok : accepts code size f.pc xs k = true)
    (ops : (code[f.pc]?.getD 0).toNat ∈ [0x30,0x3d,0x42,0x47,0x5a,0x31,0x3b,0x3e,0x5c,0x5d,0x5e,0xf1,0xfa,0xf4]) :
    extra (code[f.pc]?.getD 0).toNat xs (k (f.pc+1)) = true := by
  unfold accepts at ok
  generalize (code[f.pc]?.getD 0).toNat = op at *
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ops
  rcases ops with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact ok

private theorem observed {ys : List Nat} {k y n : Nat}
    (h : Fits xs ys) (r : ys[k]? = some y)
    (p : atIndex xs k = some n) : y = n := by
  unfold atIndex at p
  cases e : xs[k]? <;> simp only [e, Option.getD] at p
  · contradiction
  subst_vars
  exact Option.some.inj (r.symm.trans (h k n e))

private theorem literal {ys : List Nat} {x : Option Nat} {y : Nat}
    (h : Fits xs ys) (same : ∀ n, x = some n → y = n) :
    Fits (x::xs) (y::ys) := by
  rintro (_|i) n p
  · exact congrArg some (same n (Option.some.inj p))
  exact h _ _ p

private theorem set {ys : List Nat} {x : Option Nat} {y k : Nat}
    (h : Fits xs ys) (bound : k < ys.length) (same : ∀ n, x = some n → y = n) :
    Fits (xs.set k x) (ys.set k y) := by
  intro i n p
  by_cases eq : k = i
  · subst i
    rw [List.getElem?_set_self bound]
    rw [List.getElem?_set,ite_eq_left rfl] at p
    split at p <;> try contradiction
    exact congrArg some (same n (Option.some.inj p))
  rw [List.getElem?_set_ne eq] at p ⊢
  exact h _ _ p

private theorem swap {ys : List Nat} {x y k : Nat}
    (h : Fits xs (x::ys)) (r : (x::ys)[k]? = some y) :
    Fits ((xs.set 0 (atIndex xs k)).set k (atIndex xs 0)) (((x::ys).set 0 y).set k x) := by
  have i : k < (x::ys).length := (List.getElem?_eq_some_iff.mp r).choose
  apply set (set h (Nat.zero_lt_succ _) (fun _ => observed h r))
  · rw [List.length_set]; exact i
  exact fun _ => observed h (k := 0) rfl

private def Ready (cont : Nat → Stack → Bool) (b : Frame) : Prop :=
  ∃ ys, cont b.pc ys = true ∧ Fits ys b.stack

private def PureReady (cont : Nat → Stack → Bool) : Action → Prop
  | .next _ b => Ready cont b
  | _ => True

private def ExtraReady (cont : Nat → Stack → Bool) : Storage.Action → Prop
  | .next _ _ b _ => Ready cont b
  | _ => True

variable {cont : Nat → Stack → Bool}

set_option maxHeartbeats 1200000
set_option maxRecDepth 10000

private theorem pureStep (ok : branch code size f.pc (code[f.pc]?.getD 0).toNat xs cont = true)
    (fit : Fits xs f.stack) : PureReady cont (EVM.step code i f) := by
  unfold EVM.step
  dsimp only
  generalize (code[f.pc]?.getD 0).toNat = op at *
  generalize f.stack = stk at *
  split <;> first
    | exact True.intro
    | exact ⟨_,ok,(fit.drop 2).unknown _⟩
    | exact ⟨_,ok,(fit.drop 3).unknown _⟩
    | exact ⟨_,ok,(fit.drop 1).unknown _⟩
    | exact ⟨_,ok,fit.unknown _⟩
    | exact ⟨_,ok,fit.drop 1⟩
    | exact ⟨_,ok,fit.drop 2⟩
    | exact ⟨_,ok,fit.drop 3⟩
    | exact ⟨_,ok,fit⟩
    | skip
  · change known xs (fun x => decide (x+32 ≤ size) &&
      cont (f.pc+1) (none :: xs.drop 1)) = true at ok
    exact ⟨_,(Bool.and_eq_true_iff.mp (known_ok fit ok)).2,(fit.drop 1).unknown _⟩
  · exact Bool.noConfusion (show false = true from ok)
  · change known xs (fun d => cont d (xs.drop 1)) = true at ok
    split
    · exact ⟨_,known_ok fit ok,fit.drop 1⟩
    exact True.intro
  · change known xs (fun d => cont d (xs.drop 2) && cont (f.pc+1) (xs.drop 2)) = true at ok
    obtain ⟨jump,skip⟩ := Bool.and_eq_true_iff.mp (known_ok fit ok)
    split
    · exact ⟨_,skip,fit.drop 2⟩
    split
    · exact ⟨_,jump,fit.drop 2⟩
    exact True.intro
  · exact ⟨_,ok,literal fit (fun _ => Option.some.inj)⟩
  · unfold branch successors forward at ok
    dsimp only at ok
    split
    · rw [ite_eq_left (by assumption)] at ok
      exact ⟨_,ok,literal fit (fun _ => Option.some.inj)⟩
    rw [ite_eq_right (by assumption)] at ok
    split
    · rw [ite_eq_left (by assumption)] at ok
      split
      · exact ⟨_,ok,literal fit (fun _ => observed fit (by assumption))⟩
      exact True.intro
    rw [ite_eq_right (by assumption)] at ok
    split
    · rw [ite_eq_left (by assumption)] at ok
      split
      · exact ⟨_,ok,swap fit (by assumption)⟩
      exact True.intro
    split <;> exact True.intro

private theorem extraStep {op : Nat} (ok : branch code size f.pc op xs cont = true)
    (fit : Fits xs f.stack) : ExtraReady cont (Storage.extra op e f s) := by
  unfold Storage.extra
  dsimp only
  generalize f.stack = stk at *
  split
  · exact ⟨_,ok,fit.unknown _⟩
  · exact ⟨_,ok,(fit.drop 1).unknown _⟩
  · split
    · exact True.intro
    exact ⟨_,ok,fit.drop 2⟩
  · exact ⟨_,ok,(fit.drop 2).unknown _⟩
  all_goals try exact True.intro
  split
  · rename_i log
    have nw : ¬ 0 < width op := by simp [width]; omega
    have nd : ¬ (0x80 ≤ op ∧ op ≤ 0x8f) := by omega
    have ns : ¬ (0x90 ≤ op ∧ op ≤ 0x9f) := by omega
    simp only [branch, successors, forward, ite_eq_right nw, ite_eq_right nd, ite_eq_right ns, ite_eq_left log] at ok
    split
    · split
      · exact True.intro
      rw [← List.drop_drop] at ok
      exact ⟨_,ok,(fit.drop 2).drop _⟩
    exact True.intro
  exact True.intro

theorem nextBranch (ok : accepts code size f.pc xs k = true) (fit : Fits xs f.stack)
    (move : Storage.step code i e f s = .next cost guard b t) :
    ∃ ys, k b.pc ys = true ∧ Fits ys b.stack := by
  unfold accepts at ok
  unfold Storage.step at move
  cases act : EVM.step code i f <;> rw [act] at move <;> try contradiction
  · cases move
    have h := pureStep (i := i) ok fit
    rw [act] at h
    exact h
  have h := extraStep (e := e) (s := s) ok fit
  dsimp only at move
  rw [move] at h
  exact h

theorem safe (ok : check code size (fuel+1) f.pc xs = true) (fit : Fits xs f.stack) :
    (code[f.pc]?.getD 0).toNat ≠ 0x36 ∧ (code[f.pc]?.getD 0).toNat ≠ 0x37 ∧
    (∀ x ys, (code[f.pc]?.getD 0).toNat = 0x35 → f.stack = x::ys → x + 32 ≤ size) := by
  rw [check] at ok
  exact safeBranch ok fit

theorem next (ok : check code size (fuel+1) f.pc xs = true) (fit : Fits xs f.stack)
    (move : Storage.step code i e f s = .next cost guard b t) :
    ∃ ys, check code size fuel b.pc ys = true ∧ Fits ys b.stack := by
  rw [check] at ok
  exact nextBranch ok fit move

end Hence.EVM.TailCheck
