import Hence.EVM.Path
import Hence.EVM.Keccak

/-!
Single-address Cancun frames. Storage and warm keys are the projection for
`self`. The environment supplies the transaction's original slots even for a
nested frame. Like EVM.step, we represent addresses and words by their natural
values, assuming well-formed inputs. Refunds are signed and are only capped at
transaction settlement, never credited to gas left in a frame.

* https://eips.ethereum.org/EIPS/eip-2200 (SSTORE sentry and net metering)
* https://eips.ethereum.org/EIPS/eip-2929 (warm keys and rollback)
* https://eips.ethereum.org/EIPS/eip-3529 (clear refund and cap)
* https://eips.ethereum.org/EIPS/eip-214 (static frames)
* https://eips.ethereum.org/EIPS/eip-140 (REVERT)
* https://github.com/ethereum/execution-specs/tree/master/src/ethereum/forks/cancun/vm
  See gas.py and instructions/{storage,log,environment,keccak}.py.
-/
namespace Hence.EVM

/-- The function computed by the `KECCAK256` opcode. The semantics below take
    it as an instance argument, so a theorem that binds `[H : Hash]` holds for
    every hash. Everything else resolves to the deployed chain, `keccak`.
    Selectors, event topics and creation addresses never consult it. -/
class Hash where
  word : Bytes → Nat
  lt : ∀ bs, word bs < modulus

instance Hash.keccak : Hash := ⟨EVM.keccak, keccak_lt⟩

theorem Hash.keccak_word (bs : Bytes) : Hash.keccak.word bs = EVM.keccak bs := rfl

end Hence.EVM

namespace Hence.EVM.Storage

structure Env where
  original : Nat → Nat := fun _ => 0
  caller : Nat := 0
  self : Nat := 0
  static : Bool := false

structure Log where
  address : Nat
  topics : List Nat
  data : Bytes
  deriving DecidableEq, Repr

structure State where
  current : Nat → Nat := fun _ => 0
  warm : Nat → Bool := fun _ => false
  refund : Int := 0
  logs : List Log := []

def Env.Valid (e : Env) : Prop :=
  e.caller < 2^160 ∧ e.self < 2^160 ∧ ∀ k, k < modulus → e.original k < modulus

def State.Valid (s : State) : Prop :=
  ∀ k, k < modulus → s.current k < modulus

def State.touch (s : State) (k : Nat) : State :=
  { s with warm := fun x => if x = k then true else s.warm x }

def sloadCost (warm : Bool) : Nat := if warm then 100 else 2100

def sstoreCost (warm : Bool) (original current value : Nat) : Nat :=
  (if warm then 0 else 2100) +
  (if value = current ∨ current ≠ original then 100
   else if original = 0 then 20000 else 2900)

def refundDelta (original current value : Nat) : Int :=
  if value = current then 0 else
    let clear : Int :=
      if original = 0 then 0 else if value = 0 then 4800 else if current = 0 then -4800 else 0
    let restore : Int := if value ≠ original then 0 else if original = 0 then 19900 else 2800
    clear + restore

def State.store (s : State) (e : Env) (k value : Nat) : State :=
  { s.touch k with
    current := fun x => if x = k then value else s.current x
    refund := s.refund + refundDelta (e.original k) (s.current k) value }

/-- The refund limit applies once to the total transaction cost, including
    intrinsic gas, only after aggregating every committed frame. -/
def cappedRefund (used : Nat) (refund : Int) := min (used / 5) refund.toNat

@[simp] theorem State.store_at (s : State) (e : Env) (k v : Nat) :
    (s.store e k v).current k = v := by simp [store]

theorem State.store_other (s : State) (e : Env) {k x v : Nat} (h : x ≠ k) :
    (s.store e k v).current x = s.current x := by simp [store, h]

theorem State.Valid.store {s : State} (hs : s.Valid) (e : Env) (k : Nat)
    {v : Nat} (hv : v < modulus) : (s.store e k v).Valid := by
  intro x hx
  by_cases h : x = k
  · simpa [h] using hv
  · rw [State.store_other _ _ h]
    exact hs _ hx

/-- A nonterminal step carries a separate minimum gas requirement. SSTORE
    can cost just 100 gas while still requiring more than the 2300 stipend. -/
inductive Action where
  | next (cost guard : Nat) (f : Frame) (s : State)
  | halt (cost : Nat) (reverted : Bool) (data : Bytes)
  | exception
  | unsupported

/-- As in EVM.Frame, the final word can omit trailing zeros. MSIZE and
    expansion costs both round the represented length up to whole words. -/
def extend (m : Bytes) (off n : Nat) : Bytes :=
  if n = 0 ∨ off+n ≤ m.length then m else m ++ List.replicate (off+n-m.length) 0

def extra [H : Hash] (op : Nat) (e : Env) (f : Frame) (s : State) : Action :=
  let go := fun g guard stack memory state =>
    Action.next g guard ⟨f.pc+1, stack, memory⟩ state
  match op, f.stack with
  | 0x33, stack => go 2 0 (e.caller::stack) f.memory s
  | 0x54, key::stack =>
    go (sloadCost (s.warm key)) 0 (s.current key::stack) f.memory (s.touch key)
  | 0x55, key::value::stack =>
    if e.static then .exception else
      go (sstoreCost (s.warm key) (e.original key) (s.current key) value)
        2301 stack f.memory (s.store e key value)
  | 0x20, off::n::stack =>
    go (30 + 6*words n + expand f.memory off n) 0
      (H.word (slice f.memory off n)::stack) (extend f.memory off n) s
  | 0x54, _ | 0x55, _ | 0x20, _ => .exception
  | _, stack =>
    if 0xa0 ≤ op ∧ op ≤ 0xa4 then
      match stack with
      | off::n::rest =>
        let count := op - 0xa0
        if e.static || rest.length < count then .exception else
          let item := Log.mk e.self (rest.take count) (slice f.memory off n)
          go (375 + 375*count + 8*n + expand f.memory off n) 0
            (rest.drop count) (extend f.memory off n) { s with logs := s.logs ++ [item] }
      | _ => .exception
    else .unsupported

def step [H : Hash] (code : Bytes) (i : Input) (e : Env) (f : Frame) (s : State) : Action :=
  match EVM.step code i f with
  | .next g b => .next g 0 b s
  | .halt g r d => .halt g r d
  | .exception => .exception
  | .unsupported => extra (code[f.pc]?.getD 0).toNat e f s

abbrev Outcome := EVM.Result × State

/-- `entry` is the entire frame checkpoint. Segment boundaries never replace
    this checkpoint. Only RETURN/STOP can commit the accumulating state. -/
def drive [H : Hash] (code : Bytes) (i : Input) (e : Env) (entry : State) :
    Nat → Nat → Frame → State → Outcome
  | 0, _, _, _ => (.unsupported, entry)
  | fuel+1, gas, f, s =>
    match step code i e f s with
    | .next g guard b t =>
      if gas < g ∨ gas < guard ∨ b.stack.length > 1024 then (.exception, entry)
      else drive code i e entry fuel (gas-g) b t
    | .halt g r d =>
      if gas < g then (.exception, entry)
      else (.done r d (gas-g), if r then entry else s)
    | .exception => (.exception, entry)
    | .unsupported => (.unsupported, entry)

def run [H : Hash] (code : Bytes) (i : Input) (e : Env) (gas : Nat) (s : State) : Outcome :=
  drive code i e s (gas+1) gas {} s

variable {code : Bytes} {i : Input} {e : Env} {a b : Frame} {s t entry : State}
         {g guard fuel gas : Nat} {r : Bool} {d : Bytes} [H : Hash]

theorem step_next (h : EVM.step code i a = .next g b) :
    step code i e a s = .next g 0 b s := by rw [step, h]

theorem step_halt (h : EVM.step code i a = .halt g r d) :
    step code i e a s = .halt g r d := by rw [step, h]

theorem step_exception (h : EVM.step code i a = .exception) :
    step code i e a s = .exception := by rw [step, h]

def committed : Result → Bool
  | .done false _ _ => true
  | _ => false

theorem rollback
    (h : committed (drive code i e entry fuel gas a s).1 = false) :
    (drive code i e entry fuel gas a s).2 = entry := by
  induction fuel generalizing gas a s with
  | zero => rfl
  | succ n ih =>
    rw [drive] at h ⊢
    cases act : step code i e a s <;> rw [act] at h <;> simp only at h ⊢
    case next =>
      split
      · rfl
      · apply ih
        split at h <;> first | assumption | contradiction
    case halt _ r _ =>
      cases r <;> split <;> first | rfl | simp_all [committed]
    all_goals rfl

/-- A complete execution certified on the pure machine runs unchanged,
    including exceptions, on the stateful extension. -/
theorem drive_ofPure (h : EVM.drive code i fuel gas a ≠ .unsupported) :
    drive code i e entry fuel gas a s =
      (EVM.drive code i fuel gas a, if committed (EVM.drive code i fuel gas a) then s else entry) := by
  induction fuel generalizing a gas with
  | zero => exact False.elim (h rfl)
  | succ n ih =>
    rw [EVM.drive] at h ⊢
    cases act : EVM.step code i a <;> rw [act] at h <;> simp only at h ⊢
    case next =>
      simp only [drive, step_next act, Nat.not_lt_zero, false_or]
      split
      · rfl
      · apply ih
        split at h <;> first | assumption | contradiction
    case halt _ r _ =>
      rw [drive, step_halt act]
      cases r <;> simp only <;> split <;> rfl
    case exception => rw [drive, step_exception act]; rfl
    case unsupported => contradiction

theorem run_ofPure (h : EVM.run code i gas ≠ .unsupported) :
    run code i e gas s = (EVM.run code i gas, s) := by
  unfold run EVM.run
  rw [drive_ofPure h, ite_self]

/-- `cost` measures actual gas consumption. `need` also includes every
    intermediate stipend guard. Both are independent of the initial gas. -/
inductive Path (code : Bytes) (i : Input) (e : Env) :
    Frame → State → Nat → Nat → Frame → State → Prop
  | refl (a : Frame) (s : State) : Path code i e a s 0 0 a s
  | cons {a b c : Frame} {s t u : State} {g guard paid required : Nat}
      (h : step code i e a s = .next g guard b t)
      (bounds : 0 < g ∧ b.stack.length ≤ 1024)
      (tail : Path code i e b t paid required c u) :
      Path code i e a s (g + paid) (max guard (g + required)) c u

namespace Path
variable {cost need extraCost extraNeed : Nat} {c : Frame} {u : State}

theorem ofPure (p : EVM.Path code i a cost b) :
    Path code i e a s cost cost b s := by
  induction p with
  | refl => exact .refl _ _
  | cons h l _ ih =>
    simpa only [Nat.zero_max] using Path.cons (step_next h) l ih

theorem trans (p : Path code i e a s cost need b t)
    (q : Path code i e b t extraCost extraNeed c u) :
    Path code i e a s (cost + extraCost) (max need (cost + extraNeed)) c u := by
  induction p with
  | refl => simpa using q
  | cons h l _ ih =>
    rw [Nat.max_assoc, Nat.add_assoc, Nat.add_assoc, Nat.add_max_add_left]
    exact .cons h l (ih q)

theorem cost_le_need (p : Path code i e a s cost need b t) : cost ≤ need := by
  induction p with
  | refl => exact Nat.le_refl _
  | cons _ _ _ ih => exact Nat.le_trans (Nat.add_le_add_left ih _) (Nat.le_max_right _ _)

theorem drive_to (p : Path code i e a s cost need b t) (hf : gas < fuel)
    (k : Nat → Outcome)
    (tail : ∀ n g, g < n → drive code i e entry n g b t = k g) :
    drive code i e entry fuel gas a s =
      if gas < need then (.exception, entry) else k (gas-cost) := by
  induction p generalizing gas fuel with
  | refl => simpa using tail fuel gas hf
  | cons h l _ ih =>
    cases fuel with
    | zero => omega
    | succ n =>
      simp only [drive,h]
      split
      · rw [ite_eq_left (by omega)]
      · rw [ih (by omega) tail, Nat.sub_sub]
        split <;> split <;> first | rfl | omega

theorem underfunded (p : Path code i e a s cost need b t)
    (hf : gas < fuel) (low : gas < need) :
    drive code i e entry fuel gas a s = (.exception, entry) := by
  induction p generalizing gas fuel with
  | refl => omega
  | cons h l _ ih =>
    cases fuel with
    | zero => omega
    | succ n =>
      simp only [drive,h]
      split
      · rfl
      · apply ih <;> omega

theorem terminal (p : Path code i e a s cost need b t)
    (h : step code i e b t = .halt g r d) (hf : gas < fuel) :
    drive code i e entry fuel gas a s =
      if gas < max need (cost + g) then (.exception, entry)
      else (.done r d (gas - (cost+g)), if r then entry else t) := by
  let k : Nat → Outcome := fun x =>
    if x < g then (.exception, entry) else (.done r d (x-g), if r then entry else t)
  have tail : ∀ n x, x < n → drive code i e entry n x b t = k x := by
    rintro (_|n) x hx
    · omega
    · rw [drive,h]
  rw [p.drive_to hf k tail]
  simp only [k, Nat.sub_sub]
  have := p.cost_le_need
  split
  · rw [ite_eq_left (by omega)]
  · by_cases low : gas < max need (cost + g)
    · rw [ite_eq_left low, ite_eq_left (by omega)]
    · rw [ite_eq_right low, ite_eq_right (by omega)]

end Path
end Hence.EVM.Storage
