import Hence.World.CodeLocal
import Hence.World.ExecutionStorage

/-! Static coverage for calls with empty calldata and unknown value.
    Follow a bounded pure prefix, folding constants and nonzero OR tests.
    Neither the transferred amount nor the gas budget is a checker input. -/

namespace Hence.EVM.EmptyInput

/-- The function gives symbolic meaning to an unknown word. Analysis only
    inspects its tag, never evaluating the function for a sample amount. -/
inductive Word where
  | lit (x : Nat)
  | var (f : Nat → Nat)
  | nz (f : Nat → Nat) (proof : ∀ n, f n ≠ 0)

namespace Word

def val (v : Nat) : Word → Nat
  | .lit n => n
  | .var f | .nz f _ => f v

def binary (fn : Nat → Nat → Nat) (a b : Word) : Word :=
  match a,b with
  | .lit x, .lit y => .lit (fn x y)
  | _, _ => .var fun v => fn (val v a) (val v b)

theorem val_binary (v) (fn) (a b) :
    val v (binary fn a b) = fn (val v a) (val v b) := by
  cases a <;> cases b <;> rfl

def nonzero : Word → Bool
  | .lit x => x != 0
  | .nz .. => true
  | _ => false

theorem positive {a : Word} (h : nonzero a = true) (v : Nat) : val v a ≠ 0 := by
  cases a with
  | lit n => simpa [nonzero,val] using h
  | var f => contradiction
  | nz f p => exact p v

def join (a b : Word) : Word :=
  match a,b with
  | .lit x, .lit y => .lit (x ||| y)
  | x,y =>
    if h : nonzero x || nonzero y then
      .nz (fun v => val v x ||| val v y) (by
        intro v zero
        obtain ⟨hx,hy⟩ := Nat.or_eq_zero_iff.mp zero
        exact (Bool.or_eq_true_iff.mp h).elim (fun p => positive p v hx) (fun p => positive p v hy))
    else .var fun v => val v x ||| val v y

theorem val_join (v) (a b) :
    val v (join a b) = val v a ||| val v b := by
  unfold join
  split
  · rfl
  split <;> rfl

end Word

abbrev Stack := List Word

private def select (pc dest : Nat) (x : Word) (k : Nat → Bool) : Bool :=
  match x with
  | .lit n => k (if n = 0 then pc+1 else dest)
  | .nz .. => k dest
  | .var .. => false

private theorem selected {pc dest x k} (ok : select pc dest x k = true) (v : Nat) :
    k (if Word.val v x = 0 then pc+1 else dest) = true := by
  cases x with
  | lit x => exact ok
  | var f => contradiction
  | nz f h =>
    rw [ite_eq_right (show Word.val v (.nz f h) ≠ 0 from h v)]
    exact ok

/-- One abstract transition. Unknown conditions and instructions outside
    the table reject the path, even if a concrete run would terminate. -/
def advance (code : Bytes) (pc op : Nat) (xs : Stack) (k : Nat → Stack → Bool) : Bool :=
  match op,xs with
  | 0x57, .lit d :: x :: s => select pc d x (fun i => k i s)
  | 0x00, _ => true
  | 0x10, x::y::s => k (pc+1) (Word.binary (fun a b => flag (a < b)) x y :: s)
  | 0x11, x::y::s => k (pc+1) (Word.binary (fun a b => flag (a > b)) x y :: s)
  | 0x14, x::y::s => k (pc+1) (Word.binary (fun a b => flag (a = b)) x y :: s)
  | 0x16, x::y::s => k (pc+1) (Word.binary (· &&& ·) x y :: s)
  | 0x17, x::y::s => k (pc+1) (x.join y :: s)
  | 0x1c, x::y::s => k (pc+1) (Word.binary (fun a b => b >>> a) x y :: s)
  | 0x34, s => k (pc+1) (.var id :: s)
  | 0x35, _::s => k (pc+1) (.lit (read 32 []) :: s)
  | 0x36, s => k (pc+1) (.lit 0 :: s)
  | 0x50, _::s => k (pc+1) s
  | 0x5b, s => k (pc+1) s
  | 0x5f, s => k (pc+1) (.lit 0 :: s)
  | 0x60, s => k (pc+2) (.lit (read 1 (code.drop (pc+1))) :: s)
  | 0x61, s => k (pc+3) (.lit (read 2 (code.drop (pc+1))) :: s)
  | 0x63, s => k (pc+5) (.lit (read 4 (code.drop (pc+1))) :: s)
  | 0x80, x::s => k (pc+1) (x :: x :: s)
  | 0xf3, _::_::_ | 0xfd, _::_::_ => true
  | _,_ => false

def walk (code : Bytes) : Nat → Nat → Stack → Bool
  | 0, _, _ => false
  | fuel+1, pc, xs =>
    advance code pc (code[pc]?.getD 0).toNat xs (walk code fuel)

private def permits (k : Nat → Stack → Bool) (v : Nat) : Action → Prop
  | .unsupported => False
  | .next g b => 0 < g ∧ ∃ pc ys, k pc ys = true ∧ b = ⟨pc,ys.map (Word.val v),[]⟩
  | _ => True

set_option maxRecDepth 20000
set_option maxHeartbeats 1300000

-- The same tactic checks every ordinary table row against EVM.step,
-- including the stack effect, the PC and strictly positive gas cost.
private theorem advances {code : Bytes} {pc v : Nat} {xs : Stack} {k}
    (ok : advance code pc (code[pc]?.getD 0).toNat xs k = true) :
    permits k v (step code ⟨[],v⟩ ⟨pc,xs.map (Word.val v),[]⟩) := by
  unfold advance at ok
  split at ok <;> try contradiction
  all_goals
    rename_i h
    simp only [step,h,List.map_cons]
    try exact True.intro
  case h_1 => -- JUMPI. An invalid destination halts exceptionally.
    rename_i d x s
    have go := selected ok v
    by_cases zero : Word.val v x = 0
    · rw [ite_eq_left zero] at go ⊢
      exact ⟨by decide,_,_,go,rfl⟩
    rw [ite_eq_right zero] at go ⊢
    by_cases valid : Word.val v (.lit d) ∈ jumpdests code
    · rw [ite_eq_left valid]; exact ⟨by decide,_,_,go,rfl⟩
    rw [ite_eq_right valid]; exact True.intro
  all_goals
    refine ⟨by decide,_,_,ok,?_⟩
    try simp only [List.map_cons,Word.val_join,Word.val_binary,List.drop_nil]
    try rfl

-- Out of gas and stack overflow are defined outcomes even if they
-- interrupt the accepted path before its terminal instruction.
private theorem sound {fuel gas n pc v : Nat} {code : Bytes} {xs : Stack}
    (ok : walk code n pc xs = true) (lt : gas < fuel) :
    drive code ⟨[],v⟩ fuel gas ⟨pc,xs.map (Word.val v),[]⟩ ≠ .unsupported := by
  induction n generalizing pc xs fuel gas with
  | zero => contradiction
  | succ n ih =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      rw [walk] at ok
      have next := advances (v := v) ok
      rw [drive]
      cases move : step code ⟨[],v⟩ ⟨pc,xs.map (Word.val v),[]⟩ <;> rw [move] at next
      case unsupported => exact next.elim
      case exception => simp
      case halt => dsimp only; split <;> simp
      case next =>
        obtain ⟨paid,_,_,pass,rfl⟩ := next
        dsimp only
        split
        · simp
        · apply ih pass; omega

/-- A failed path, including an exhausted search bound, proves nothing. -/
def check (code : Bytes) := walk code 64 0 []

theorem supported {code : Bytes} (ok : check code = true) (v gas : Nat) :
    run code ⟨[],v⟩ gas ≠ .unsupported :=
  sound (xs:=[]) (pc:=0) (n:=64) ok (Nat.lt_succ_self gas)

end Hence.EVM.EmptyInput

namespace Hence.World.Execution.Coverage
open Calls

/-- Reuse the whole-code test before narrowing to the empty input. -/
def emptyInput (code : Bytes) := localOnly code || EVM.EmptyInput.check code

theorem emptyInput_total {j : State} {f : Frame} {code : Bytes}
    (cert : emptyInput code = true) (data : f.data = [])
    (installed : j.ledger.code f.codeAt = code) (native : precompile f.codeAt = false) :
    ∃ a, run j f = some a := by
  rcases Bool.or_eq_true_iff.mp cert with leaf | path
  · exact local_total leaf installed native
  have supported : EVM.run code (Pure.input f) f.gas ≠ .unsupported := by
    rw [Pure.input,data]
    exact EVM.EmptyInput.supported path _ _
  have localOk : (localRun j f).1 ≠ .unsupported := by
    rw [localRun,installed,EVM.Storage.run_ofPure supported]
    exact supported
  rw [run_storage native localOk,observe]
  cases out : (localRun j f).1 <;> simp [Pure.observed] <;> contradiction

end Hence.World.Execution.Coverage
