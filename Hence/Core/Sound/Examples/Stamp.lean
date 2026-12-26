import Hence.Core.Sound
import Hence.Core.Exec.Rules

/-! A contract that takes ether from anybody and stores the time of the last
payment. Two facts are checked on it:

* A runtime that cannot do this has no certificate, whatever storage layout,
  gas bounds and initcode come with it.
* "The last payment is not in the future" follows from the specification, and
  holds in every history whose block times never decrease. -/
namespace Hence.Core.Sound.Stamp
open Hence.Core Exec
open EVM (Hash)
open World hiding Bytes
open World.Execution Storage

def take : Spec.Body := .step 1 [] (.write "last" [] (.set (.ctx .time))) .stop

def spec : Core.Spec where
  name := "Stamp"
  tables := [{name := "last", value := .uint}]
  creation := {name := "constructor", payable := true, body := .stop}
  receive := some {name := "receive", payable := true, body := take}

theorem valid (s : Spec.State) : Spec.Valid spec s :=
  ⟨fun t m keys => by rw [List.mem_singleton.mp m]; rfl,fun _ m => absurd m List.not_mem_nil⟩

def after (s : Spec.State) (now : Nat) : Spec.State := s.update [⟨"last",[],.set now⟩]

theorem receives (s : Spec.State) (c : Spec.Ctx) :
    spec.enter s c .plain = .done ⟨after s c.time,[],[]⟩ := by
  change Spec.Method.flow spec false _ s c [] = _
  unfold Spec.Method.flow
  rw [ite_eq_right (by decide),ite_eq_right (fun h => absurd h.2 (by decide))]
  change Spec.finish spec false [] [] {state := s, updates := [⟨"last",[],.set c.time⟩]} = _
  unfold Spec.finish
  rw [ite_eq_right (by decide),Spec.commit_direct (t := after s c.time) (by simp) (by simp [Spec.deltas,Spec.clash,Spec.assigned])
    (by simp [Spec.deltas,Spec.funded,Spec.debits]) (by simp [Spec.deltas,Spec.solved]) rfl (valid _)
    (.inr fun _ m => absurd m List.not_mem_nil)]

/-! ### Runtimes that refuse -/

def me : Address := 2^159

def world (code : EVM.Bytes) : State := {ledger := {state := {}, code := fun a => if a = me then code else []}}

/-- A payment of nothing with more gas than a transaction may use. -/
def frame : World.Frame := ⟨me,me,1,0,[],2^32,false⟩

theorem sane (code : EVM.Bytes) : Sane (world code) frame where
  ether := by
    have none_ : ∀ n, total (held fun _ => 0) n = 0 := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih => rw [total,ih]; unfold held; split <;> rfl
    unfold supply
    change total (held fun _ => 0) _ < _
    rw [none_]; exact Nat.two_pow_pos 256
  gas := by change 2^32 ≤ allowance 0; decide
  value := by decide
  data := by decide

/-- A certified runtime takes the payment. -/
theorem must {P : Package} {init : EVM.Bytes} {need : Nat} (cert : P.Certificate init need)
    (same : P.spec = spec) (none_ : P.holes = []) {a : Outcome} (ran : LocalCreate.run (world P.runtime) frame = some a)
    (quiet : (factoryGame (world P.runtime) frame).asked Hash.keccak = [])
    (alone : talks (frame.gas+1) (start (world P.runtime) frame) = []) (plain : P.layout.named = []) :
    a.exit = .returned [] := by
  have native : World.Calls.precompile me = false := by decide
  have safe : ¬ Collides Hash.keccak P.layout.risk [] := Collides.none_plain plain
  have input : Abi.input P.spec frame.data = .plain := rfl
  have entry : P.Entry [] me (world P.runtime) frame (.idle .empty) :=
    ⟨⟨rfl,rfl⟩,Nat.zero_le _,native,sane _,fun _ _ => Nat.two_pow_pos _,
      ⟨by change P.Image (if me = me then P.runtime else []); rw [ite_eq_left rfl]; exact P.image_self,
        fun _ _ => Package.fixed_none none_ _ _,fun _ _ => Nat.two_pow_pos 256,fun _ _ => Nat.two_pow_pos 256,
        fun _ _ => rfl,fun _ e => by cases e; exact .empty,⟨by unfold Package.lock; split <;> rfl,
        by
          have zero : P.cells .empty = fun _ => 0 := by
            funext c; exact P.cells_zero fun _ _ => rfl
          rw [zero]; exact .empty,
        by rw [same]; exact valid _⟩,fun _ _ => .free (by rw [same]; rfl) _ _⟩,
      by rw [quiet]; exact fun _ m => m,safe,cert.runtime.rely native safe _⟩
  obtain ⟨ψ,acts,_⟩ := cert.runtime.acts entry ran
  have flow : P.flow (ctx (world P.runtime) frame) (Abi.input P.spec frame.data) (.idle .empty) =
      .done ⟨after .empty 0,[],[]⟩ := by
    rw [input]
    change P.spec.enter .empty (ctx (world P.runtime) frame) .plain = _
    rw [same]; exact receives _ _
  rw [alone] at acts
  cases acts with
  | short low =>
    have limit := cert.affordable.block
    have bare := cert.affordable.bare
    have claim : P.claim frame.data = P.bare := rfl
    rw [claim] at low
    change 2^32 < P.bare + 0 at low
    change P.block ≤ 2^32 at limit
    omega
  | unhelped _ why =>
    -- too little gas, the depth 1024 or a library without code, and there is nothing of this
    have limit := cert.affordable.block
    have bare := cert.affordable.bare
    have claim : P.claim frame.data = P.bare := rfl
    rw [claim] at why
    change P.block ≤ 2^32 at limit
    rcases why with low | deep | ⟨_,none_,_⟩
    · change 2^32 < P.bare + 0 at low; omega
    · change 1024 ≤ 0 at deep; omega
    · cases none_
  | static ro => cases ro
  | failed why n g walk fails =>
    rw [flow,show P.foreign [] = [] from rfl,List.take_nil] at walk
    cases walk
    rcases fails with fails | fails
    · cases fails
    · exact fails.elim
  | done r walk exit =>
    rw [flow] at walk
    cases walk
    rw [exit,input,same]
    rfl

/-- PUSH0 PUSH0 REVERT as runtime. -/
theorem no_revert {P : Package} (same : P.spec = spec) (none_ : P.holes = []) (code : P.runtime = [0x5f,0x5f,0xfd])
    (plain : P.layout.named = []) (init : EVM.Bytes) (need : Nat) : ¬ P.Certificate init need := fun cert => by
  have := must cert same none_ (a := ⟨world P.runtime,.reverted [],2^32-4,[]⟩) (by rw [code]; rfl)
    (by rw [code]; rfl) (by rw [code]; rfl) plain
  cases this

/-- INVALID as runtime. -/
theorem no_invalid {P : Package} (same : P.spec = spec) (none_ : P.holes = []) (code : P.runtime = [0xfe])
    (plain : P.layout.named = []) (init : EVM.Bytes) (need : Nat) : ¬ P.Certificate init need := fun cert => by
  have := must cert same none_ (a := ⟨world P.runtime,.exception,0,[]⟩) (by rw [code]; rfl)
    (by rw [code]; rfl) (by rw [code]; rfl) plain
  cases this

/-! ### The block time -/

def Past (s : Spec.State) (now : Nat) : Prop := s "last" [] ≤ now

theorem lasting {P : Package} (same : P.spec = spec) : P.Lasting Past where
  ages old le := Nat.le_trans old le
  enter := by
    intro me now s c i r real old runs
    rw [same] at runs
    match i with
    | .plain =>
      rw [receives] at runs
      cases runs
      exact Nat.le_of_eq real.time
    | .method .. | .invalid => cases runs

end Hence.Core.Sound.Stamp
