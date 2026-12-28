import Hence.Core.Exec.Attr
import Hence.Core.Exec.Quote
import Hence.Core.Math.Rounding
import Hence.Core.Exec.Text

/-! Rewrite rules of the condition prover. None of them mentions a contract. -/
namespace Hence.Core
open EVM

/-! ### Flows

The equations of `Spec.Meaning` with their matches replaced by two functions
that have rules of their own. -/
namespace Spec

def pick {α : Type} (o : Option Nat) (none zero more : α) : α :=
  match o with
  | .none => none
  | some 0 => zero
  | some _ => more

def given {α β : Type} (o : Option α) (none : β) (some : α → β) : β :=
  match o with
  | .none => none
  | .some a => some a

/-- `k v`, where `v` is written only once. A value that the specification names
does not become a part of everything that uses it. -/
def named {β : Type} (v : Nat) (k : Nat → β) : β := k v
def namedAll {β : Type} : List Nat → (List Nat → β) → β
  | [], k => k []
  | v :: vs, k => named v fun v => namedAll vs fun vs => k (v :: vs)

theorem namedAll_eq {β : Type} (vs : List Nat) (k : List Nat → β) : namedAll vs k = k vs := by
  induction vs generalizing k with
  | nil => rfl
  | cons v vs ih => exact ih fun vs => k (v :: vs)

noncomputable def settle (vs : List Nat) (logs : List Log) : Commit → Flow
  | .ok t => .done ⟨t,vs,logs⟩
  | .fail => .fail .empty
  | .stuck => .stuck

variable {p : Core.Spec} {first : Bool} {c : Ctx} {f : Frame} {next : Frame → Flow}

@[core_flow] theorem values_nil (ws : List Nat) : Abi.values [] ws = [] := by
  unfold Abi.values; rfl

/-- The value of an assignment, or the number `n` if there is none. These equations stand for the `match` in `result`. If the
simplifier reduced that `match` itself, the kernel would compute both sides, and it adds a constant like 2^96 in steps of one. -/
def assignedOr (n : Nat) : List Nat → Nat
  | v :: _ => v
  | [] => n
@[core_flow] theorem assignedOr_cons (n v : Nat) (vs : List Nat) : assignedOr n (v :: vs) = v := rfl
@[core_flow] theorem assignedOr_nil (n : Nat) : assignedOr n [] = n := rfl
theorem result_assigned (ds : List Delta) (start : Nat) :
    result ds start = assignedOr (start - debits ds + credits ds) (assigned ds) := by
  unfold result assignedOr; rfl

/-! What the source says about calldata that is not properly encoded. The word `short` changes no value, and only `wide` cuts one. -/
@[core_flow] theorem trim_cuts (short created wide answers : Bool) (slots : List Slot) (vs : List Nat) :
    Abi.trim ⟨short,created,wide,answers⟩ slots vs = Abi.cuts wide slots vs := rfl
@[core_flow] theorem cuts_whole (slots : List Slot) (vs : List Nat) : Abi.cuts false slots vs = vs := rfl
@[core_flow] theorem cuts_wide (slots : List Slot) (vs : List Nat) :
    Abi.cuts true slots vs = ((flat slots).zip vs).map fun (s,v) => s.wire.cut v := rfl
-- As the code does it, so that both name the same place of a table. The mask is on the right, see `mask_value`.
@[core_flow] theorem cut_uint (bits n : Nat) : Wire.cut (.uint bits) n = n &&& (2^bits-1) := (Nat.and_two_pow_sub_one_eq_mod n bits).symm
@[core_flow] theorem cut_int (bits n : Nat) : Wire.cut (.int bits) n = n &&& (2^bits-1) := (Nat.and_two_pow_sub_one_eq_mod n bits).symm
@[core_flow] theorem cut_address (n : Nat) : Wire.cut .address n = n &&& (2^160-1) := (Nat.and_two_pow_sub_one_eq_mod n 160).symm
@[core_flow high] theorem cut_full (d : Bytes) : Wire.cut (.uint 256) (read 32 d) = read 32 d := Nat.mod_eq_of_lt (read_lt 32 d)
@[core_flow] theorem cut_bool (n : Nat) : Wire.cut .bool n = if n = 0 then 0 else 1 := rfl
@[core_flow] theorem cut_ack (n : Nat) : Wire.cut .ack n = if n = 0 then 0 else 1 := rfl
@[core_flow] theorem cut_word (n : Nat) : Wire.cut .bytes32 n = n := rfl
@[core_flow] theorem cut_string (n : Nat) : Wire.cut .string n = n := rfl
@[core_flow] theorem cut_pair (n : Nat) : Wire.cut .pair n = n := rfl

@[core_flow] theorem pick_none {α : Type} (n z m : α) : pick none n z m = n := rfl
@[core_flow] theorem pick_some {α : Type} (v : Nat) (n z m : α) :
    pick (some v) n z m = if v = 0 then z else m := by cases v <;> rfl
@[core_flow] theorem pick_ite {α : Type} (q : Prop) [Decidable q] (a b : Option Nat) (n z m : α) :
    pick (if q then a else b) n z m = if q then pick a n z m else pick b n z m := by split <;> rfl
@[core_flow] theorem given_none {α β : Type} (n : β) (k : α → β) : given none n k = n := rfl
@[core_flow] theorem given_some {α β : Type} (a : α) (n : β) (k : α → β) :
    given (some a) n k = k a := rfl
@[core_flow] theorem given_ite {α β : Type} (q : Prop) [Decidable q] (a b : Option α) (n : β)
    (k : α → β) : given (if q then a else b) n k = if q then given a n k else given b n k := by
  split <;> rfl

/-! An expression has the form `if defined then some value else none`. Its cases
stay inside, so what follows it is written once. -/
section
variable {q d e : Prop} [Decidable q] [Decidable d] [Decidable e] {a b : Nat}
@[core_flow] theorem both_some : (if q then some a else some b) = some (if q then a else b) := by
  split <;> rfl
@[core_flow] theorem first_some : (if q then (if d then some a else none) else some b) =
    if q → d then some (if q then a else b) else none := by
  by_cases q <;> by_cases d <;> simp_all
@[core_flow] theorem second_some : (if q then some a else if e then some b else none) =
    if ¬q → e then some (if q then a else b) else none := by
  by_cases q <;> by_cases e <;> simp_all
@[core_flow] theorem both_guarded :
    (if q then (if d then some a else none) else if e then some b else none) =
      if (q → d) ∧ (¬q → e) then some (if q then a else b) else none := by
  by_cases q <;> by_cases d <;> by_cases e <;> simp_all
@[core_flow] theorem none_some : (if q then none else some b) = if ¬q then some b else none := by
  split <;> simp_all
@[core_flow] theorem none_guarded : (if q then none else if e then some b else none) =
    if ¬q ∧ e then some b else none := by
  by_cases q <;> by_cases e <;> simp_all
@[core_flow] theorem guarded_none : (if q then (if d then some a else none) else none) =
    if q ∧ d then some a else none := by
  by_cases q <;> by_cases d <;> simp_all
end

theorem named_eq {β : Type} (v : Nat) (k : Nat → β) : named v k = k v := rfl
theorem named_ite {β : Type} (q : Prop) [Decidable q] (a b : Nat) (k : Nat → β) :
    named (if q then a else b) k = if q then named a k else named b k := by split <;> rfl

/-- A value that is as short as a name. -/
def brief (e : Lean.Expr) : Bool :=
  (e.find? fun t => t.isAppOf ``ite || t.isAppOf ``dite || t.isAppOf ``HAdd.hAdd || t.isAppOf ``HMul.hMul ||
    t.isAppOf ``HSub.hSub || t.isAppOf ``HDiv.hDiv || t.isAppOf ``HMod.hMod || t.isAppOf ``HPow.hPow).isNone

open Lean Meta in
simproc_decl named_brief (named _ _) := fun e => do
  let #[_,v,k] := e.getAppArgs | return .continue
  unless brief (← instantiateMVars v) do return .continue
  return .visit {expr := k.beta #[v], proof? := some (← mkAppM ``named_eq #[v,k])}

/-- The value gets its name once it is known. -/
@[core_flow high] theorem given_value {β : Type} (a : Nat) (n : β) (k : Nat → β) :
    given (some a) n k = named a k := rfl

/-! The simplifier visits the arguments of a function before it applies a rule to it. What follows a
statement is a function of the state, and there it would find the whole rest of the method about a state
that it does not know, once for every statement. So these functions are rewritten as soon as the argument
that decides about them is simplified, before anything visits the others. -/

open Lean Meta in
/-- Simplifies one argument and applies a rule to the result. -/
def deciding (i : Nat) (e : Lean.Expr) : SimpM Simp.Step := do
  let args := e.getAppArgs
  let some x := args[i]? | return .continue
  let mut r ← Simp.mkCongrArg (mkAppN e.getAppFn args[:i]) (← Simp.simp x)
  for a in args[i+1:] do r ← Simp.mkCongrFun r a
  match ← Simp.rewritePost false r.expr with
  | .visit r' | .done r' | .continue (some r') => return .visit (← r.mkEqTrans r')
  | .continue none => return .continue

simproc_decl given_first (given _ _ _) := deciding 2
simproc_decl pick_first (pick _ _ _ _) := deciding 1
simproc_decl namedAll_first (namedAll _ _) := deciding 1
simproc_decl step_first (Step.run _ _ _ _ _ _) := deciding 3
simproc_decl body_first (Body.run _ _ _ _ _ _ _) := deciding 4

@[core_flow] theorem namedAll_nil {β : Type} (k : List Nat → β) : namedAll [] k = k [] := rfl
@[core_flow] theorem namedAll_cons {β : Type} (v : Nat) (vs : List Nat) (k : List Nat → β) :
    namedAll (v :: vs) k = named v fun v => namedAll vs fun vs => k (v :: vs) := rfl

/-- A checked operation inside an expression moves its test outward. -/
@[core_flow] theorem bind_ite {α β : Type} (q : Prop) [Decidable q] (a b : Option α)
    (k : α → Option β) : (if q then a else b).bind k = if q then a.bind k else b.bind k := by
  split <;> rfl
@[core_flow] theorem bind_some' {α β : Type} (a : α) (k : α → Option β) : (some a).bind k = k a := rfl
@[core_flow] theorem bind_none' {α β : Type} (k : α → Option β) : (none : Option α).bind k = none := rfl
@[core_flow] theorem map_ite {α β : Type} (q : Prop) [Decidable q] (a b : Option α) (k : α → β) :
    (if q then a else b).map k = if q then a.map k else b.map k := by split <;> rfl

@[core_flow] theorem getD_ite {α : Type} (q : Prop) [Decidable q] (a b : Option α) (d : α) :
    (if q then a else b).getD d = if q then a.getD d else b.getD d := by split <;> rfl

@[core_flow] theorem failure_empty (p : Spec) : Abi.failure p .empty = [] := rfl
@[core_flow] theorem failure_text (p : Spec) (m : String) :
    Abi.failure p (.text m) = Abi.message m := rfl
@[core_flow] theorem failure_error (p : Spec) (name : String) (args : List Nat) :
    Abi.failure p (.error name args) = ((p.errors.find? (·.name == name)).map fun d =>
      EVM.write 4 (EVM.methodID d.canonical) ++ Abi.encode d.inputs args).getD [] := by
  unfold Abi.failure; dsimp only; cases p.errors.find? (·.name == name) <;> rfl
@[core_flow] theorem failure_passed (p : Spec) (data : Bytes) : Abi.failure p (.passed data) = data := rfl
@[core_flow] theorem failure_ite (p : Spec) (q : Prop) [Decidable q] (a b : Failure) :
    Abi.failure p (if q then a else b) = if q then Abi.failure p a else Abi.failure p b := by
  split <;> rfl

@[core_flow] theorem exit_empty (p : Spec) : Abi.exit p .empty = .reverted [] := rfl
@[core_flow] theorem exit_invalid (p : Spec) : Abi.exit p .invalid = .exception := rfl
@[core_flow] theorem exit_text (p : Spec) (m : String) : Abi.exit p (.text m) = .reverted (Abi.failure p (.text m)) := rfl
@[core_flow] theorem exit_error (p : Spec) (name : String) (args : List Nat) :
    Abi.exit p (.error name args) = .reverted (Abi.failure p (.error name args)) := rfl
@[core_flow] theorem exit_passed (p : Spec) (data : Bytes) : Abi.exit p (.passed data) = .reverted data := rfl
@[core_flow] theorem exit_ite (p : Spec) (q : Prop) [Decidable q] (a b : Failure) :
    Abi.exit p (if q then a else b) = if q then Abi.exit p a else Abi.exit p b := by
  split <;> rfl
@[core_flow] theorem reverted_same (a b : Bytes) : (World.Exit.reverted a = .reverted b) = (a = b) := by rw [World.Exit.reverted.injEq]
@[core_flow] theorem reverted_exception (a : Bytes) : (World.Exit.reverted a = .exception) = False := by simp
@[core_flow] theorem exception_reverted (a : Bytes) : (World.Exit.exception = .reverted a) = False := by simp

/-! ### Choices

`max ? P`, `min ? P` and `? P` with a linear constraint have one closed form. -/

open Classical in
/-- What a step of choice does with its constraint. -/
noncomputable def choice (k : Choice) (P : Nat → Prop) (next : Nat → Flow) : Flow :=
  if h : ∃ n, k.Picks P n then next h.choose
  else if k = .only ∧ ∃ n, P n then .stuck else .fail .empty

@[core_flow] theorem step_choose (k : Choice) (test : Expr) :
    (Step.choose k test).run p first c f next =
      choice k (fun n => test.eval f.state c (f.env ++ [n]) = some 1) fun n => next (f.bind [n]) := rfl

@[core_flow] theorem bool_one (q : Prop) [Decidable q] : ((if q then 1 else 0) = 1) ↔ q := by
  split <;> simp_all

theorem choice_eq {k : Choice} {P : Nat → Prop} {next : Nat → Flow} {n : Nat} (h : k.Picks P n) :
    choice k P next = next n := by
  have e : ∃ n, k.Picks P n := ⟨n,h⟩
  unfold choice
  rw [dite_eq_left e,Choice.Picks.unique e.choose_spec h]

theorem choice_none {k : Choice} {P : Nat → Prop} {next : Nat → Flow} (h : ∀ n, ¬ k.Picks P n)
    (one : k ≠ .only) : choice k P next = .fail .empty := by
  unfold choice
  rw [dite_eq_right (by simpa using h),ite_eq_right (by simp [one])]

theorem choice_max {P : Nat → Prop} {next : Nat → Flow} {n : Nat} (h : Math.IsMax P n) :
    choice .greatest P next = next n := choice_eq h
theorem choice_min {P : Nat → Prop} {next : Nat → Flow} {n : Nat} (h : Math.IsMin P n) :
    choice .least P next = next n := choice_eq h

/-- A condition that does not speak about the number is a test like any other. A subtraction inside of the formula
gives one. -/
@[core_flow] theorem choice_and (k : Choice) (c : Prop) [Decidable c] (P : Nat → Prop) (next : Nat → Flow) :
    choice k (fun n => c ∧ P n) next = if c then choice k P next else .fail .empty := by
  by_cases h : c
  · simp only [h,true_and,ite_true]
  · unfold choice
    have none_ : ¬ ∃ n, k.Picks (fun n => c ∧ P n) n := by
      rintro ⟨n,p⟩
      cases k <;> exact h p.1.1
    rw [ite_eq_right h,dite_eq_right none_,ite_eq_right fun ⟨_,_,p⟩ => h p.1]
/-- The same for a choice between two properties, as in
`max ? { if supply == 0 then n <= amount else n * assets <= amount * supply }`. Each side is a property that a formula or
a loop of the code can meet. -/
@[core_flow] theorem choice_ite (k : Choice) (c : Prop) [Decidable c] (a b : Nat → Nat) (next : Nat → Flow) :
    choice k (fun n => (if c then a n else b n) = 1) next =
      if c then choice k (fun n => a n = 1) next else choice k (fun n => b n = 1) next := by
  by_cases h : c <;> simp only [h,ite_true,ite_false]
@[core_flow] theorem choice_and' (k : Choice) (c : Prop) [Decidable c] (P : Nat → Prop) (next : Nat → Flow) :
    choice k (fun n => P n ∧ c) next = if c then choice k P next else .fail .empty := by
  simp only [and_comm (b := c),choice_and]

@[core_flow] theorem max_all (next : Nat → Flow) :
    choice .greatest (fun _ => True) next = .fail .empty :=
  choice_none (fun n h => by have := h.2 (n+1) trivial; omega) (by decide)
@[core_flow] theorem max_le (b : Nat) (next : Nat → Flow) :
    choice .greatest (fun n => n ≤ b) next = named b next := choice_eq ⟨Nat.le_refl _,fun _ h => h⟩
@[core_flow] theorem max_mul (a b : Nat) (next : Nat → Flow) :
    choice .greatest (fun n => n * a ≤ b) next = if a = 0 then .fail .empty else named (b / a) next := by
  by_cases h : a = 0
  · rw [ite_eq_left h]; subst h
    exact choice_none (fun n h => by have := h.2 (n+1) (by simp); omega) (by decide)
  · rw [ite_eq_right h]
    exact choice_eq (next := next) ⟨Nat.div_mul_le_self _ _,fun m k => (Nat.le_div_iff_mul_le (by omega)).mpr k⟩
@[core_flow] theorem max_mul' (a b : Nat) (next : Nat → Flow) :
    choice .greatest (fun n => a * n ≤ b) next = if a = 0 then .fail .empty else named (b / a) next := by
  simp only [Nat.mul_comm a,max_mul]
@[core_flow] theorem min_le (b : Nat) (next : Nat → Flow) :
    choice .least (fun n => b ≤ n) next = named b next := choice_eq ⟨Nat.le_refl _,fun _ h => h⟩
/-- The quotient rounded up, in the form that needs no remainder. -/
theorem ceil_pred {a b : Nat} (ha : a ≠ 0) (hb : b ≠ 0) :
    Math.Rounding.ceil b a = 1 + (b - 1) / a := by
  apply Nat.le_antisymm
  · rw [Math.Rounding.ceil_le (by omega),Nat.add_mul,Nat.one_mul]
    have e := Nat.div_add_mod (b-1) a
    have r := Nat.mod_lt (b-1) (show 0 < a by omega)
    rw [Nat.mul_comm] at e
    omega
  · have h := (Math.Rounding.ceil_le (n := b) (d := a) (k := Math.Rounding.ceil b a) (by omega)).mp
      (Nat.le_refl _)
    have pos : 0 < Math.Rounding.ceil b a := by
      apply Nat.pos_of_ne_zero
      intro z; rw [z] at h; omega
    have : (b - 1) / a < Math.Rounding.ceil b a := by
      rw [Nat.div_lt_iff_lt_mul (by omega)]; omega
    omega

@[core_flow] theorem min_mul (a b : Nat) (next : Nat → Flow) :
    choice .least (fun n => b ≤ n * a) next =
      if b ≠ 0 → a ≠ 0 then named (if b = 0 then 0 else 1 + (b - 1) / a) next else .fail .empty := by
  by_cases e : b = 0
  · rw [ite_eq_left (fun x => absurd e x),ite_eq_left e]
    exact choice_eq ⟨by simp [e],fun _ _ => Nat.zero_le _⟩
  · by_cases h : a = 0
    · rw [ite_eq_right (fun x => x e h)]; subst h
      exact choice_none (fun n h => by have := h.1; simp at this; omega) (by decide)
    · rw [ite_eq_left (fun _ => h),ite_eq_right e,← ceil_pred h e]
      exact choice_eq (next := next) ⟨(Math.Rounding.ceil_le (by omega)).mp (Nat.le_refl _),
        fun m k => (Math.Rounding.ceil_le (by omega)).mpr k⟩
@[core_flow] theorem min_mul' (a b : Nat) (next : Nat → Flow) :
    choice .least (fun n => b ≤ a * n) next =
      if b ≠ 0 → a ≠ 0 then named (if b = 0 then 0 else 1 + (b - 1) / a) next else .fail .empty := by
  simp only [Nat.mul_comm a,min_mul]

/-! ### Rules about every key -/

theorem every_nil {P : List Nat → Prop} (h : P []) : ∀ ks, keysFit [] ks → P ks := by
  intro ks fit; cases ks with
  | nil => exact h
  | cons => exact fit.elim
theorem every_cons {t : Ty} {ts : List Ty} {P : List Nat → Prop}
    (h : ∀ k, t.has k = true → ∀ ks, keysFit ts ks → P (k :: ks)) :
    ∀ ks, keysFit (t :: ts) ks → P ks := by
  intro ks fit; cases ks with
  | nil => exact fit.elim
  | cons k ks => exact h k fit.1 ks fit.2

/-! Equal parts make equal data. No step here unfolds anything, one side may be
the hash of a signature. -/

theorem append_eq {a a' b b' : EVM.Bytes} (h : a = a') (k : b = b') : a ++ b = a' ++ b' := by
  rw [h,k]
theorem write_eq {n n' x x' : Nat} (h : n = n') (k : x = x') :
    EVM.write n x = EVM.write n' x' := by rw [h,k]
theorem cons_eq {α : Type} {x x' : α} {xs xs' : List α} (h : x = x') (k : xs = xs') :
    x :: xs = x' :: xs' := by rw [h,k]
theorem log_eq {a a' : Nat} {t t' : List Nat} {d d' : EVM.Bytes} (h : a = a') (k : t = t')
    (l : d = d') : EVM.Storage.Log.mk a t d = EVM.Storage.Log.mk a' t' d' := by rw [h,k,l]

/-- A text that is known in advance, as the words that the code writes. -/
def spells (n : Nat) (bs ws : List Nat) : Bool :=
  bs.all (· < 256) && pack bs == n && Abi.padded (bs.map UInt8.ofNat) == ws.flatMap (EVM.write 32)

/-- Words one after another, without an empty end. -/
def joined : List Nat → EVM.Bytes
  | [] => []
  | [w] => EVM.write 32 w
  | w :: ws => EVM.write 32 w ++ joined ws

theorem joined_eq (ws : List Nat) : joined ws = ws.flatMap (EVM.write 32) := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    cases ws with
    | nil => exact (List.append_nil _).symm
    | cons v ws => rw [joined,ih,List.flatMap_cons (x := w)]; nofun

theorem text_spelled {n : Nat} (bs ws : List Nat) (ok : spells n bs ws = true) :
    Abi.text (Abi.unpack n) = joined (bs.length :: ws) := by
  simp only [spells,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨small,rfl⟩,same⟩ := ok
  rw [Abi.unpack_pack bs small,Abi.text,same,List.length_map,joined_eq,List.flatMap_cons]

open Lean Meta in
simproc_decl text_known (Abi.text (Abi.unpack _)) := fun e => do
  let some n ← Nat.fromExpr? e.appArg!.appArg! | return .continue
  let mut bs := []
  let mut rest := n
  while rest != 0 do
    bs := (rest-1) % 256 :: bs
    rest := (rest-1) / 256
  let filled := bs ++ List.replicate ((32-bs.length%32)%32) 0
  let ws := (List.range (filled.length/32)).map fun i => ((filled.drop (32*i)).take 32).foldl (256*·+·) 0
  let ok ← mkDecideProof (← mkEq (← mkAppM ``spells #[mkNatLit n,toExpr bs,toExpr ws]) (.const ``Bool.true []))
  let words ← (bs.length :: ws).mapM fun w => mkAppM ``EVM.write #[mkNatLit 32,mkNatLit w]
  let out ← words.dropLast.foldrM (fun a b => mkAppM ``HAppend.hAppend #[a,b]) words.getLast!
  let proof ← mkAppM ``text_spelled #[toExpr bs,toExpr ws,ok]
  return .visit {expr := out, proof? := some (← mkExpectedTypeHint proof (← mkEq e out))}

/-! Pieces of a stored number or string. -/

@[core_flow,core_word] theorem piece_low (v : Nat) : Piece.limbLow.of v = v % EVM.modulus := rfl
@[core_flow,core_word] theorem piece_high (v : Nat) : Piece.limbHigh.of v = v / EVM.modulus := rfl

@[core_flow,core_word] theorem piece_compact (v : Nat) :
    Piece.compact.of v = if v < 36893488147419103231 then v else 36893488147419103231 := rfl
@[core_flow,core_word] theorem piece_spill (v : Nat) :
    Piece.spill.of v = if v < 36893488147419103231 then 0 else v := rfl
@[core_flow,core_word] theorem piece_whole (v : Nat) : Piece.whole.of v = v := rfl
@[core_flow] theorem piece_ite (p : Piece) (q : Prop) [Decidable q] (a b : Nat) :
    p.of (if q then a else b) = if q then p.of a else p.of b := by split <;> rfl
/-- The type of a string bounds its length. The number itself is never compared. -/
@[core_flow ↓] theorem packed_length (n most : Nat) : n < packed most ↔ Piece.length.of n ≤ most :=
  Abi.packed_iff n most
@[core_flow] theorem text_size (v : Nat) :
    (Abi.text (Abi.unpack v)).length = 32 + 32*((Piece.length.of v + 31)/32) := Abi.text_length _

/-- The bytes of a string that is known in advance. -/
def spell (n : Nat) : List Nat := (Abi.unpack n).map (·.toNat)

open Lean Meta in
simproc_decl piece_known (Piece.of _ _) := fun e => do
  let some n ← Nat.fromExpr? e.appArg! | return .continue
  let p := e.appFn!.appArg!
  let some piece ← (do
      if p.isConstOf ``Piece.length then return some Piece.length
      if p.isAppOfArity ``Piece.word 1 then if let some i ← Nat.fromExpr? p.appArg! then return some (Piece.word i)
      if p.isConstOf ``Piece.head then return some Piece.head
      return none) | return .continue
  let out := mkNatLit (piece.of n)
  let same ← mkEq e out
  let bs := toExpr (spell n)
  let type := (← whnf (← inferType (← mkAppOptM ``Piece.spelled #[p,mkNatLit n,out,bs]))).bindingDomain!
  let ok ← mkDecideProof type
  return .done {expr := out, proof? := some (← mkExpectedTypeHint (← mkAppOptM ``Piece.spelled #[p,mkNatLit n,out,bs,ok]) same)}

theorem _root_.Hence.Core.Exec.joined_not {a b c : Nat} (is : a = b) (no : ¬ a = c) : ¬ b = c := is ▸ no

theorem flag_one {x : Nat} (small : x < 2) (h : ¬ x = 0) : x = 1 := by omega

/-! The code selects between `u` and `v` with the word `flag * (u ^^^ v) % 2^256 ^^^ v`. Once the flag is known the
remainder says nothing and one of the two is left. -/

theorem select_small {a b : Nat} (ha : a < 115792089237316195423570985008687907853269984665640564039457584007913129639936)
    (hb : b < 115792089237316195423570985008687907853269984665640564039457584007913129639936) :
    a ^^^ b < 115792089237316195423570985008687907853269984665640564039457584007913129639936 :=
  Nat.xor_lt_two_pow (n := 256) ha hb
theorem select_word {a b : Nat} (ha : a < 115792089237316195423570985008687907853269984665640564039457584007913129639936)
    (hb : b < 115792089237316195423570985008687907853269984665640564039457584007913129639936) :
    (a ^^^ b) % 115792089237316195423570985008687907853269984665640564039457584007913129639936 = a ^^^ b :=
  Nat.mod_eq_of_lt (select_small ha hb)
theorem select_trimmed (n : Nat) {x : Nat} (h : x < 115792089237316195423570985008687907853269984665640564039457584007913129639936) :
    Piece.trimmed n x < 115792089237316195423570985008687907853269984665640564039457584007913129639936 := Piece.trimmed_lt n h
theorem select_same (a b : Nat) : (a = b ^^^ a) = (b = 0) := by
  refine propext ⟨fun h => ?_,fun h => by rw [h,Nat.zero_xor]⟩
  have e : a ^^^ a = b ^^^ a ^^^ a := congrArg (· ^^^ a) h
  rw [Nat.xor_assoc,Nat.xor_self,Nat.xor_zero] at e
  exact e.symm
theorem select_same' (a b : Nat) : (a = a ^^^ b) = (b = 0) := by rw [Nat.xor_comm a b]; exact select_same a b

/-- A condition selects one of two texts. -/
@[core_flow] theorem text_ite (q : Prop) [Decidable q] (a b : Nat) :
    Abi.text (Abi.unpack (if q then a else b)) = if q then Abi.text (Abi.unpack a) else Abi.text (Abi.unpack b) := by
  split <;> rfl
@[core_flow] theorem length_ite (q : Prop) [Decidable q] (a b : EVM.Bytes) :
    (if q then a else b).length = if q then a.length else b.length := by split <;> rfl

/-- Puts the condition of a solver next to its measure. -/
theorem regroup {o m r : Prop} (h : (m ∧ r) ∧ o) : (o ∧ m) ∧ r := ⟨⟨h.2,h.1.1⟩,h.1.2⟩

theorem eq_ite {α : Type} {q : Prop} [Decidable q] {a x y : α} (yes : q → a = x)
    (no : ¬ q → a = y) : a = if q then x else y := by
  by_cases h : q
  · rw [ite_eq_left h]; exact yes h
  · rw [ite_eq_right h]; exact no h

@[core_flow] theorem bool_num (q : Prop) [Decidable q] : ((if q then 1 else 0) = 0) ↔ ¬ q := by
  split <;> simp_all

/-! Conditions of a specification are numbers. `and` and `or` choose between them. -/

@[core_flow] theorem both_not (q : Prop) [Decidable q] (x : Option Nat) :
    ((if q then some 0 else x) = some 1) ↔ ¬ q ∧ x = some 1 := by split <;> simp_all
@[core_flow] theorem both_yes (q : Prop) [Decidable q] (x : Option Nat) :
    ((if q then x else some 0) = some 1) ↔ q ∧ x = some 1 := by split <;> simp_all
@[core_flow] theorem either_yes (q : Prop) [Decidable q] (x : Option Nat) :
    ((if q then some 1 else x) = some 1) ↔ q ∨ x = some 1 := by split <;> simp_all
@[core_flow] theorem either_not (q : Prop) [Decidable q] (x : Option Nat) :
    ((if q then x else some 1) = some 1) ↔ ¬ q ∨ x = some 1 := by split <;> simp_all

@[core_flow] theorem num_both_not (q : Prop) [Decidable q] (x : Nat) :
    ((if q then 0 else x) = 1) ↔ ¬ q ∧ x = 1 := by split <;> simp_all
@[core_flow] theorem num_both_yes (q : Prop) [Decidable q] (x : Nat) :
    ((if q then x else 0) = 1) ↔ q ∧ x = 1 := by split <;> simp_all
@[core_flow] theorem num_either_yes (q : Prop) [Decidable q] (x : Nat) :
    ((if q then 1 else x) = 1) ↔ q ∨ x = 1 := by split <;> simp_all
@[core_flow] theorem num_either_not (q : Prop) [Decidable q] (x : Nat) :
    ((if q then x else 1) = 1) ↔ ¬ q ∨ x = 1 := by split <;> simp_all

theorem both_num (p q : Prop) [Decidable p] [Decidable q] :
    (((if p then 1 else 0) &&& (if q then 1 else 0)) = 0) ↔ ¬ (p ∧ q) := by
  by_cases p <;> by_cases q <;> simp_all

@[core_flow] theorem run_stop (back : List Nat → Frame → Flow) :
    Body.stop.run p first c f back next = next f := rfl
@[core_flow] theorem run_ret (es : List Expr) (back : List Nat → Frame → Flow) :
    (Body.ret es).run p first c f back next =
      given (f.evalAll c es) (.fail .empty) (back · f) := by
  rw [Body.run]; cases f.evalAll c es <;> rfl
@[core_flow] theorem run_step (n : Nat) (names : List String) (st : Step) (rest : Body) (back : List Nat → Frame → Flow) :
    (Body.step n names st rest).run p first c f back next =
      st.run p first c f fun g => rest.run p first c g back next := rfl
@[core_flow] theorem run_branch (n : Nat) (t : Expr) (yes no rest : Body)
    (back : List Nat → Frame → Flow) :
    (Body.branch n t yes no rest).run p first c f back next =
      pick (f.eval c t) (.fail .empty)
        (no.run p first c f back fun g => rest.run p first c {g with env := f.env} back next)
        (yes.run p first c f back fun g => rest.run p first c {g with env := f.env} back next) := by
  rw [Body.run]; cases f.eval c t with
  | none => rfl
  | some v => cases v <;> rfl
@[core_flow] theorem run_inline (n : Nat) (name : String) (names : List String) (args : List Expr) (body rest : Body)
    (back : List Nat → Frame → Flow) :
    (Body.inline n name names args body rest).run p first c f back next =
      given (f.evalAll c args) (.fail .empty) fun vs => namedAll vs fun vs => body.run p first c {f with env := vs}
        (fun vs g => rest.run p first c {g with env := f.env ++ vs} back next)
        (fun g => rest.run p first c {g with env := f.env ++ []} back next) := by
  rw [Body.run]; cases f.evalAll c args with
  | none => rfl
  | some vs => rw [given_some,namedAll_eq]

@[core_flow] theorem step_bind (e : Expr) : (Step.bind e).run p first c f next =
    given (f.eval c e) (.fail .empty) fun v => next (f.bind [v]) := by
  unfold Step.run; dsimp only; cases f.eval c e <;> rfl
@[core_flow] theorem step_require (t : Expr) (why : Reason) :
    (Step.require t why).run p first c f next =
      pick (f.eval c t) (.fail .empty) (.fail (why.eval p f c [])) (next f) := by
  unfold Step.run; dsimp only; cases f.eval c t with
  | none => rfl
  | some v => cases v <;> rfl
@[core_flow] theorem step_write (t : String) (ks : List Expr) (ch : Change) :
    (Step.write t ks ch).run p first c f next =
      given (f.evalAll c ks) (.fail .empty) fun ks => given (ch.eval f c) (.fail .empty) fun d =>
        next {f with updates := f.updates ++ [⟨t,ks,d⟩]} := by
  unfold Step.run; dsimp only
  cases f.evalAll c ks <;> cases ch.eval f c <;> rfl
@[core_flow] theorem step_emit (e : String) (es : List Expr) :
    (Step.emit e es).run p first c f next =
      given (f.evalAll c es) (.fail .empty) fun vs =>
        given (p.events.find? (·.name == e)) (.fail .empty) fun d =>
          if accepts (d.inputs.map Prod.fst) vs then next {f with logs := f.logs ++ [⟨e,vs⟩]}
          else .fail .empty := by
  unfold Step.run; dsimp only
  cases f.evalAll c es <;> cases p.events.find? (·.name == e) <;> rfl

@[core_flow] theorem finish_eq (outs : List Slot) (vs : List Nat) : finish p first outs vs f =
    if accepts outs vs then settle vs f.logs (commit p first f.state f.updates) else .fail .empty := by
  unfold finish
  by_cases h : accepts outs vs = true
  · rw [ite_eq_right (by simp [h]),ite_eq_left h]
    cases commit p first f.state f.updates <;> rfl
  · rw [ite_eq_left h,ite_eq_right h]

/-! ### Final states -/

/-- The places that either side mentions. -/
def touched (us : List Update) : List (String × List Nat) := us.map fun u => (u.table,u.keys)

theorem deltas_none {us : List Update} {t : String} {ks : List Nat}
    (h : (t,ks) ∉ touched us) : deltas us t ks = [] := by
  unfold deltas
  rw [List.filter_eq_nil_iff.mpr ?_]
  · rfl
  intro u mem hit
  simp only [Bool.and_eq_true,beq_iff_eq] at hit
  exact h (List.mem_map.mpr ⟨u,mem,by rw [hit.1,hit.2]⟩)

theorem commit_nil {s : State} : commit p false s [] = .ok s := by
  unfold commit; rw [ite_eq_left ⟨rfl,rfl⟩]

/-- Updates without an unknown. -/
theorem commit_direct {s t : State} {us : List Update} (some_ : us ≠ [])
    (calm : ∀ u ∈ us, clash (deltas us u.table u.keys) = false)
    (covered : ∀ u ∈ us, funded (deltas us u.table u.keys) (s u.table u.keys) = true)
    (known : ∀ u ∈ us, solved (deltas us u.table u.keys) = false)
    (state : s.update us = t) (valid : Valid p t)
    (keeps : first = true ∨ ∀ i ∈ p.invariants, i.rule.Keeps s t) :
    commit p first s us = .ok t := by
  have changes : Changes us s t := by
    intro table keys
    dsimp only
    by_cases touch : (table,keys) ∈ touched us
    · obtain ⟨u,mem,eq⟩ := List.mem_map.mp touch
      cases eq
      rw [ite_eq_right (by rw [known u mem]; decide),← state]
      rfl
    · rw [deltas_none touch,← state]
      simp only [solved,List.any_nil,Bool.false_eq_true,↓reduceIte,State.update,deltas_none touch]
  unfold commit
  rw [ite_eq_right (fun h => some_ h.1),
    ite_eq_right (by simpa [List.any_eq_true] using fun u m => calm u m),
    ite_eq_right (by simpa [List.all_eq_true] using fun u m => covered u m),
    ite_eq_right (by simpa [List.any_eq_true] using fun u m => known u m)]
  dsimp only
  rw [state,ite_eq_right (not_not_intro valid.1),ite_eq_left ⟨changes,valid,keeps⟩]

/-- A debit that the value at entry does not cover. -/
theorem commit_short {s : State} {us : List Update}
    (calm : ∀ u ∈ us, clash (deltas us u.table u.keys) = false)
    (open_ : ∃ u ∈ us, funded (deltas us u.table u.keys) (s u.table u.keys) = false) :
    commit p first s us = .fail := by
  obtain ⟨u,mem,no⟩ := open_
  unfold commit
  rw [ite_eq_right (fun h => by rw [h.1] at mem; cases mem),
    ite_eq_right (by simpa [List.any_eq_true] using fun u m => calm u m),ite_eq_left]
  intro all
  have := List.all_eq_true.mp all u mem
  rw [no] at this
  cases this

end Spec

namespace Exec
open Spec

variable {σ : Val}

theorem post_none [Hash] {rows : List Row} {s : State} {t : String} {ks : List Nat}
    (h : ∀ r ∈ rows, ¬ (t = r.table ∧ ks = r.keys.map (W.den σ))) : post σ rows s t ks = s t ks := by
  induction rows with
  | nil => rfl
  | cons r rows ih =>
    change (if t = r.table ∧ ks = r.keys.map (W.den σ) then _ else post σ rows s t ks) = _
    rw [ite_eq_right (h r List.mem_cons_self)]
    exact ih fun x m => h x (List.mem_cons_of_mem _ m)

/-- Two final states agree if they agree wherever one of them changed. -/
theorem update_post [Hash] {rows : List Row} {s : State} {us : List Update}
    (h : ∀ x ∈ touched us ++ rows.map (fun r => (r.table,r.keys.map (W.den σ))),
      result (deltas us x.1 x.2) (s x.1 x.2) = post σ rows s x.1 x.2) :
    s.update us = post σ rows s := by
  funext t ks
  by_cases a : (t,ks) ∈ touched us ++ rows.map (fun r => (r.table,r.keys.map (W.den σ)))
  · exact h _ a
  · simp only [List.mem_append,not_or] at a
    rw [post_none fun r mem hit => a.2 (List.mem_map.mpr ⟨r,mem,by rw [hit.1,hit.2]⟩)]
    unfold State.update
    rw [deltas_none a.1]
    rfl

/-! ### Words -/

section
variable [H : Hash] (σ : Val) (a b : W)

omit H in
theorem ite_congr' {α : Type} {p q : Prop} [Decidable p] [Decidable q] (h : p ↔ q) (x y : α) :
    (if p then x else y) = if q then x else y := by
  by_cases e : p
  · rw [ite_eq_left e,ite_eq_left (h.mp e)]
  · rw [ite_eq_right e,ite_eq_right (mt h.mpr e)]

/-- The last bytes of a written word: selectors of errors are stored so. -/
@[core_word] theorem slice_end {off n w : Nat} (h : off + n = w) (x : Nat) :
    EVM.slice (EVM.write w x) off n = EVM.write n x := by
  subst h
  rw [write_append,slice_pad,List.drop_append_of_le_length (by simp),List.length_append]
  simp [List.drop_eq_nil_of_le,List.take_of_length_le]

/-- The last word of a text: its bytes, and zeros behind them. A compiler writes the zeros over the end of what it has copied. -/
@[core_word] theorem slice_padded {n m : Nat} (h : n + m = 32) (x : Nat) :
    EVM.slice (EVM.write 32 x) 0 n ++ EVM.slice (EVM.write 32 0) 0 m = EVM.write 32 (x / 256^m * 256^m) := by
  rw [Exec.write_part _ (by omega),Exec.write_part _ (by omega),Nat.zero_div,show 32-0-n = m by omega,← h,write_append,
    Nat.mul_div_cancel _ (Nat.pow_pos (by decide)),← write_mod m (x/256^m*256^m),Nat.mul_mod_left]
@[core_word] theorem slice_padded_on {n m : Nat} (h : n + m = 32) (x : Nat) (r : EVM.Bytes) :
    EVM.slice (EVM.write 32 x) 0 n ++ (EVM.slice (EVM.write 32 0) 0 m ++ r) = EVM.write 32 (x / 256^m * 256^m) ++ r := by
  rw [← List.append_assoc,slice_padded h]

@[core_word] theorem lt_value : (W.bin .lt a b).den σ = if a.den σ < b.den σ then 1 else 0 :=
  ite_congr' Iff.rfl 1 0
@[core_word] theorem gt_value : (W.bin .gt a b).den σ = if b.den σ < a.den σ then 1 else 0 :=
  ite_congr' Iff.rfl 1 0
@[core_word] theorem eq_value : (W.bin .eq a b).den σ = if a.den σ = b.den σ then 1 else 0 :=
  ite_congr' Iff.rfl 1 0
@[core_word] theorem iszero_value : (W.un .iszero a).den σ = if a.den σ = 0 then 1 else 0 :=
  ite_congr' Iff.rfl 1 0
@[core_word] theorem add_value : (W.bin .add a b).den σ = (a.den σ + b.den σ) % modulus := rfl
@[core_word] theorem sub_value :
    (W.bin .sub a b).den σ = (a.den σ + modulus - b.den σ) % modulus := rfl
@[core_word] theorem mul_value : (W.bin .mul a b).den σ = (a.den σ * b.den σ) % modulus := rfl
@[core_word] theorem div_value : (W.bin .div a b).den σ = a.den σ / b.den σ := rfl
@[core_word] theorem mod_value :
    (W.bin .mod a b).den σ = if b.den σ = 0 then 0 else a.den σ % b.den σ := rfl
@[core_word] theorem and_value : (W.bin .and a b).den σ = a.den σ &&& b.den σ := rfl
/-- Compilers put a mask on either side. -/
@[core_word high] theorem mask_value (m : Nat) : (W.bin .and (.lit m) b).den σ = b.den σ &&& (m % modulus) := by
  rw [W.den,W.den]; exact Nat.and_comm _ _
@[core_word] theorem or_value : (W.bin .or a b).den σ = a.den σ ||| b.den σ := rfl
@[core_word] theorem xor_value : (W.bin .xor a b).den σ = a.den σ ^^^ b.den σ := rfl
@[core_word] theorem shr_value : (W.bin .shr a b).den σ = b.den σ >>> a.den σ := rfl
@[core_word] theorem shl_value : (W.bin .shl a b).den σ =
    if a.den σ < 256 then (b.den σ <<< a.den σ) % modulus else 0 := rfl
@[core_word] theorem not_value : (W.un .not a).den σ = modulus - 1 - a.den σ := rfl
@[core_word] theorem addmod_value (c : W) : (W.addmod a b c).den σ =
    if c.den σ = 0 then 0 else (a.den σ + b.den σ) % c.den σ := by rw [W.den]
@[core_word] theorem mulmod_value (c : W) : (W.mulmod a b c).den σ =
    if c.den σ = 0 then 0 else (a.den σ * b.den σ) % c.den σ := by rw [W.den]
omit H in
/-- A numeral, so that literals compute. -/
@[core_word] theorem modulus_value : modulus =
    115792089237316195423570985008687907853269984665640564039457584007913129639936 := by decide
@[core_word] theorem ite_value (c : W) :
    (W.ite c a b).den σ = if c.den σ = 0 then b.den σ else a.den σ := by rw [W.den]
@[core_word] theorem lit_value (n : Nat) : (W.lit n).den σ = n % modulus := by rw [W.den]
@[core_word] theorem var_value (i : Nat) : (W.var i).den σ = σ.var i := by rw [W.den]
@[core_word] theorem caller_value : W.caller.den σ = σ.frame.sender.val := by rw [W.den]
@[core_word] theorem self_value : W.self.den σ = σ.frame.owner.val := by rw [W.den]
@[core_word] theorem value_value : W.value.den σ = σ.frame.value := by rw [W.den]
@[core_word] theorem time_value : W.time.den σ = σ.base.ledger.state.timestamp.val := by rw [W.den]
@[core_word] theorem bal_value (e : Nat) : (W.bal e).den σ = σ.balance e := by rw [W.den]
@[core_word] theorem codeSize_value (e : Nat) : (W.codeSize e a).den σ = σ.codeSize e (a.den σ) := by rw [W.den]
omit H in
/-- There is no code at the address `a`. -/
def Val.Nobody (σ : Val) (e a : Nat) : Prop := σ.codeSize e a = 0
omit H in
theorem codeSize_lt (e n : Nat) : σ.codeSize e n < modulus := Nat.mod_lt _ (by decide)
/-- The balance that the specification means is the one at entry. -/
theorem ctx_entry : ctx σ.base σ.frame = ⟨σ.frame.sender.val,σ.frame.owner.val,σ.frame.value,σ.balance 0,
    σ.base.ledger.state.timestamp.val⟩ := rfl
@[core_word] theorem size_value : (W.size .data).den σ = σ.frame.data.length := by rw [W.den]; rfl
@[core_word] theorem code_size : (W.size .code).den σ = (σ.buf .code).length := by rw [W.den]
/-- A word that is copied is the one that a load would give, also behind the end, where both read zeros. The length of what
stands there need not be known. -/
@[core_word] theorem code_copied (b : Buf) (off : Nat) : EVM.slice (σ.buf b) off 32 = write 32 (read 32 ((σ.buf b).drop off)) :=
  (slice_read _ _).symm
@[core_word] theorem data_copied (off : Nat) : EVM.slice σ.frame.data off 32 = write 32 (read 32 (σ.frame.data.drop off)) :=
  (slice_read _ _).symm
@[core_word] theorem code_value (off : Nat) :
    (W.word .code off).den σ = read 32 ((σ.buf .code).drop off) := by rw [W.den]
@[core_word high] theorem arg_fetch : (W.fetch .data a).den σ = read 32 (σ.frame.data.drop (a.den σ)) := by rw [W.den]; rfl
@[core_word] theorem code_fetch (b : Buf) : (W.fetch b a).den σ = read 32 ((σ.buf b).drop (a.den σ)) := by rw [W.den]
/-- The code clears the bytes behind the end of a string. How many depends on its length. -/
@[core_word high] theorem trimmed_value (n : Nat) (from_ : Buf) :
    (W.bin .shl (.bin .shl (.lit n) a) (.bin .shr (.bin .shl (.lit n) a) (.fetch from_ b))).den σ =
      Piece.trimmed ((W.bin .shl (.lit n) a).den σ) ((W.fetch from_ b).den σ) := by
  generalize W.bin .shl (.lit n) a = c
  have small : (W.fetch from_ b).den σ < 2^256 := by rw [W.den]; exact read_lt 32 _
  generalize W.fetch from_ b = b at small
  change (if c.den σ < 256 then ((b.den σ >>> c.den σ) <<< c.den σ) % modulus else 0) = b.den σ / 2^c.den σ * 2^c.den σ
  split
  · rw [Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq]
    exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_mul_le_self _ _) small)
  · next far =>
    rw [Nat.div_eq_of_lt (Nat.lt_of_lt_of_le small (Nat.pow_le_pow_right (by decide) (by omega))),Nat.zero_mul]
/-- A mask of the first bits of a word keeps what `Piece.trimmed` keeps. -/
theorem high_mask {x : Nat} (small : x < 2^256) (c : Nat) :
    (modulus - 1 - 115792089237316195423570985008687907853269984665640564039457584007913129639935 >>> c) &&& x = Piece.trimmed (256 - c) x := by
  have ones : 115792089237316195423570985008687907853269984665640564039457584007913129639935 >>> c < 2^256 :=
    Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) (by decide)
  rw [show modulus - 1 - 115792089237316195423570985008687907853269984665640564039457584007913129639935 >>> c = 2^256 - (115792089237316195423570985008687907853269984665640564039457584007913129639935 >>> c + 1) by
    change 2^256 - 1 - _ = _; omega]
  apply Nat.eq_of_testBit_eq
  intro i
  unfold Piece.trimmed
  rw [← Nat.shiftRight_eq_div_pow,← Nat.shiftLeft_eq,Nat.testBit_and,Nat.testBit_two_pow_sub_succ ones,Nat.testBit_shiftRight,
    show (115792089237316195423570985008687907853269984665640564039457584007913129639935 : Nat) = 2^256 - 1 from rfl,Nat.testBit_two_pow_sub_one,Nat.testBit_shiftLeft,Nat.testBit_shiftRight]
  by_cases h : i < 256
  · by_cases k : 256 - c ≤ i
    · rw [Nat.add_sub_cancel' k]; simp [h,k]; omega
    · simp [h,k]; omega
  · have far : 256 - c + (i - (256 - c)) = i := by omega
    rw [far,Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le small (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt h)))]
    simp

/-- Solidity clears the bytes behind the end of a string with a mask of its first bytes. -/
@[core_word high] theorem masked_value (from_ : Buf) :
    (W.bin .and (.un .not (.bin .shr c (.lit 115792089237316195423570985008687907853269984665640564039457584007913129639935))) (.fetch from_ b)).den σ =
      Piece.trimmed (256 - c.den σ) ((W.fetch from_ b).den σ) := by
  have small : (W.fetch from_ b).den σ < 2^256 := by rw [W.den]; exact read_lt 32 _
  exact high_mask small _

@[core_word high] theorem value_masked (from_ : Buf) :
    (W.bin .and (.fetch from_ b) (.un .not (.bin .shr c (.lit 115792089237316195423570985008687907853269984665640564039457584007913129639935)))).den σ =
      Piece.trimmed (256 - c.den σ) ((W.fetch from_ b).den σ) := by
  have small : (W.fetch from_ b).den σ < 2^256 := by rw [W.den]; exact read_lt 32 _
  change _ &&& _ = _
  rw [Nat.and_comm]
  exact high_mask small _
@[core_word] theorem arg_value (off : Nat) :
    (W.word .data off).den σ = read 32 (σ.frame.data.drop off) := by rw [W.den]; rfl

end

end Exec
end Hence.Core
