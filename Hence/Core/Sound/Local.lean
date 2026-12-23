import Hence.Core.Sound.Creation
import Hence.World.ExecutionStorage

/-! Constructors that CREATE can run.

`LocalCreate` executes initcode on the interpreter of `EVM.Storage`, which has
no calls, no transient storage and no block data. `Exec.isolated` walks the
initcode once more and checks that it uses nothing else. Then both
interpreters agree, so a certificate for a creation transaction also covers
the creation by another contract. -/
namespace Hence.Core
open EVM (Bytes Hash modulus)
open World hiding Bytes
open World.Calls World.Execution Storage Sound

namespace Exec

/-- Instructions of the full machine that a constructor under CREATE lacks. -/
def outward (op : Nat) : Bool :=
  [0x30,0x31,0x37,0x3b,0x3d,0x3e,0x42,0x47,0x5a,0x5c,0x5d,0x5e,0xf0,0xf1,0xf4,0xfa].contains op

/-- Every path of the code stays on the small interpreter. -/
def isolated (c : Code) : Nat → Sym → Bool
  | 0, _ => false
  | n+1, s => !outward ((c.bytes[s.pc]?.getD 0).toNat) && match symStep c s with
    | .stop .. => true
    | .ask q => isolated c n (s.assume (q.fact true)) && isolated c n (s.assume (q.fact false))
    | .go cost guard t => isolated c n (s.charge cost guard t).tidy
    | _ => false

variable [H : Hash]

private abbrev small (p : Process) : EVM.Storage.Action :=
  EVM.Storage.step (Execution.image p) (Pure.input p.env) (context p.journal p.env) p.cpu
    (project p.journal p.env.owner)

private theorem inward {p : Process} (op : outward (opcode p) = false)
    (stop : small p = .unsupported) : step p = .unsupported := by
  have e : step p = extra p := by unfold step; rw [show EVM.Storage.step _ _ _ _ _ = _ from stop]
  rw [e]
  have none_ : beginCall p = .unsupported := by
    unfold beginCall
    change (match parse ((Execution.image p)[p.cpu.pc]?.getD 0) p.cpu.stack with
      | .unsupported => _ | .underflow => _ | .call m => _) = _
    have : parse ((Execution.image p)[p.cpu.pc]?.getD 0) p.cpu.stack = .unsupported := by
      unfold opcode at op
      unfold parse
      split <;> first
        | rfl
        | (rename_i eq _; rw [eq] at op; contradiction)
        | (rename_i eq; rw [eq] at op; contradiction)
    rw [this]
  unfold opcode at op
  unfold extra
  dsimp only
  split <;> first
    | (rename_i eq _; rw [eq] at op; contradiction)
    | (rename_i eq; rw [eq] at op; contradiction)
    | rw [none_]

/-- The small interpreter does not get stuck. -/
def Runs (p : Process) : Prop :=
  ∀ entry m, p.env.gas < m → (EVM.Storage.drive (Execution.image p) (Pure.input p.env)
    (context p.journal p.env) entry m p.env.gas p.cpu (project p.journal p.env.owner)).1 ≠ .unsupported

theorem isolated_sound {c : Code} {n : Nat} {ρ : Val} {s : Sym} {p : Process} (j : State)
    (ok : isolated c n s = true) (wf : ρ.WF) (path : s.holds ρ) (pos : 0 < s.vars)
    (img : c.For (Execution.image p)) (h : At ρ s p) (asked : ∀ b ∈ Storage.hashed j p, b ∈ ρ.asked) :
    Runs p := by
  induction n generalizing s ρ p with
  | zero => contradiction
  | succ n ih =>
    have sound := step_sound h wf path (fun b e => asked b (Storage.hashed_here e)) img
    rw [isolated,Bool.and_eq_true] at ok
    obtain ⟨op,ok⟩ := ok
    have known : ∀ b, c.bytes[s.pc]? = some b → outward (opcode p) = false := by
      intro b at_
      rw [at_] at op
      rw [h.op img at_]
      simpa using op
    have byte : ∃ b, c.bytes[s.pc]? = some b := by
      cases at_ : c.bytes[s.pc]? with
      | some b => exact ⟨b,rfl⟩
      | none =>
        have : symStep c s = .stuck "execution leaves the checked code" := by
          unfold symStep; rw [at_]
        rw [this] at ok; contradiction
    have op := byte.elim known
    split at ok <;> rename_i act
    · -- halt
      rename_i cost k data
      rw [act] at sound
      have stops : ∀ q, step p ≠ .next q := by
        intro q e
        cases k with
        | fault => rw [show step p = _ from sound] at e; contradiction
        | returned | reverted =>
          obtain ⟨d,_,e'⟩ := sound
          rw [e'] at e
          split at e <;> contradiction
      have moves : step p ≠ .unsupported := by
        intro e
        cases k with
        | fault => rw [show step p = _ from sound] at e; contradiction
        | returned | reverted =>
          obtain ⟨d,_,e'⟩ := sound
          rw [e'] at e
          split at e <;> contradiction
      intro entry m room
      cases m with
      | zero => omega
      | succ m =>
        rw [EVM.Storage.drive]
        cases one : small p with
        | unsupported => exact absurd (inward op one) moves
        | exception => rw [show EVM.Storage.step _ _ _ _ _ = _ from one]; nofun
        | halt g r d =>
          rw [show EVM.Storage.step _ _ _ _ _ = _ from one]
          dsimp only
          split <;> nofun
        | next g guard b t =>
          have go : step p = advance p g guard b (patch p.journal p.env.owner t) := by
            unfold step; rw [show EVM.Storage.step _ _ _ _ _ = _ from one]
          rw [show EVM.Storage.step _ _ _ _ _ = _ from one]
          dsimp only
          by_cases low : p.env.gas < g ∨ p.env.gas < guard ∨ b.stack.length > 1024
          · rw [ite_eq_left low]; nofun
          · rw [advance,ite_eq_right low] at go
            exact absurd go (stops _)
    · rename_i q
      rw [Bool.and_eq_true] at ok
      rcases q.total ρ with f | f
      · exact ih ok.1 wf (s := s.assume (q.fact true)) (assume_holds wf path f) pos img
          (h.keep rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) asked
      · exact ih ok.2 wf (s := s.assume (q.fact false)) (assume_holds wf path f) pos img
          (h.keep rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) asked
    · rename_i cost guard t
      rw [act] at sound
      obtain ⟨paid,floor,cpu,k,go,pos',le,leg,at'⟩ := sound
      obtain ⟨σ,ag,wf',path',pos'',_,_,_,same,_⟩ :=
        tidy_step (s := s.charge cost guard t) wf path pos
      intro entry m room
      cases m with
      | zero => omega
      | succ m =>
        rw [EVM.Storage.drive]
        cases one : small p with
        | unsupported =>
          rw [inward op one] at go
          unfold advance at go
          split at go <;> contradiction
        | exception => rw [show EVM.Storage.step _ _ _ _ _ = _ from one]; nofun
        | halt g r d =>
          rw [show EVM.Storage.step _ _ _ _ _ = _ from one]
          dsimp only
          split <;> nofun
        | next g floor' b u =>
          have go' : step p = advance p g floor' b (patch p.journal p.env.owner u) := by
            unfold step; rw [show EVM.Storage.step _ _ _ _ _ = _ from one]
          rw [show EVM.Storage.step _ _ _ _ _ = _ from one]
          dsimp only
          by_cases low : p.env.gas < g ∨ p.env.gas < floor' ∨ b.stack.length > 1024
          · rw [ite_eq_left low]; nofun
          · rw [ite_eq_right low]
            rw [advance,ite_eq_right low] at go'
            have go := go.symm.trans go'
            unfold advance at go
            split at go
            · contradiction
            have q : next p paid cpu k = next p g b (patch p.journal p.env.owner u) := Action.next.inj go
            have at' : At ρ (s.charge cost guard t) (next p paid cpu k) :=
              at'.keep rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
            have at' := q ▸ at'
            have less := next_lt go'
            have img' : c.For (Execution.image (next p g b (patch p.journal p.env.owner u))) := by
              exact img
            have := ih ok wf' path' pos'' img' (same _ at') (fun b m => by
              rw [ag.asked]
              exact asked b (Storage.hashed_next go' less b m)) entry m
                (by change p.env.gas - g < m; change p.env.gas - g < p.env.gas at less; omega)
            have owned : project (next p g b (patch p.journal p.env.owner u)).journal
              (next p g b (patch p.journal p.env.owner u)).env.owner = u := project_patch _ _ _
            rw [owned] at this
            exact this
    · contradiction

end Exec

/-! ### Both interpreters hash the same -/

section
variable [H : Hash]

omit H in
private theorem same_question (p : Process) : localQuestion (image p) p.cpu = question p := rfl

theorem construct_covers {n : Nat} {p : Process} (entry : EVM.Storage.State) (j : State)
    (low : p.env.gas < n)
    (runs : (EVM.Storage.drive (image p) (Pure.input p.env) (context p.journal p.env) entry n
      p.env.gas p.cpu (project p.journal p.env.owner)).1 ≠ .unsupported) :
    ∀ b ∈ (follow j n p).asked H, b ∈ (construct (image p) (Pure.input p.env)
      (context p.journal p.env) entry n p.env.gas p.cpu (project p.journal p.env.owner)).asked H := by
  induction n generalizing p with
  | zero => omega
  | succ n ih =>
    intro b hb
    rw [follow,Game.asked_bind,move_eval,move_asked] at hb
    rw [EVM.Storage.drive] at runs
    rw [construct,Game.asked_bind,localMove_eval,localMove_asked,same_question]
    refine List.mem_append.mpr ((List.mem_append.mp hb).imp id fun hb => ?_)
    cases one : EVM.Storage.step (image p) (Pure.input p.env) (context p.journal p.env) p.cpu
      (project p.journal p.env.owner) with
    | unsupported => rw [one] at runs; exact absurd rfl runs
    | exception => rw [step,one] at hb; cases hb
    | halt g r d =>
      have go : step p = if p.env.gas < g then .halt .exception 0
          else .halt (if r then .reverted d else .returned d) (p.env.gas-g) := by
        unfold step; rw [one]
      rw [go] at hb
      by_cases low : p.env.gas < g
      · rw [ite_eq_left low] at hb; cases hb
      · rw [ite_eq_right low] at hb; cases hb
    | next g guard c t =>
      have go : step p = advance p g guard c (patch p.journal p.env.owner t) := by
        unfold step; rw [one]
      rw [one] at runs
      dsimp only at runs ⊢
      by_cases low : p.env.gas < g ∨ p.env.gas < guard ∨ c.stack.length > 1024
      · rw [go,advance,ite_eq_left low] at hb; cases hb
      · rw [ite_eq_right low] at runs ⊢
        rw [advance,ite_eq_right low] at go
        have less := next_lt go
        rw [go] at hb
        have := ih (p := next p g c (patch p.journal p.env.owner t))
          (by change p.env.gas - g < n; change p.env.gas - g < p.env.gas at less; omega)
          (by
            rw [show project (next p g c (patch p.journal p.env.owner t)).journal
              (next p g c (patch p.journal p.env.owner t)).env.owner = t from project_patch _ _ _]
            exact runs) b hb
        rw [show project (next p g c (patch p.journal p.env.owner t)).journal
          (next p g c (patch p.journal p.env.owner t)).env.owner = t from project_patch _ _ _] at this
        exact this

end

/-! ### The certificate -/

/-- The initcode runs under CREATE as well, whoever creates the contract. -/
def Package.Isolated (P : Package) (init : Bytes) : Prop :=
  ∀ [Hash] {o : Order}, o.Lawful → Spec.accepts P.spec.creation.inputs o.args = true →
    (P.initcode init o).length ≤ 49152 →
    (localRun (o.entry (P.initcode init o)) (o.frame (P.initcode init o))).1 ≠ .unsupported

/-- Checked by computation, like the certificate of the constructor itself. -/
theorem Package.Isolated.of_check {P : Package} {init : Bytes} {n : Nat}
    (ok : Exec.isolated (Exec.Code.ofBytes init) n {} = true) : P.Isolated init := by
  intro H o lawful args small
  let c := P.initcode init o
  let j := o.entry c
  let f := o.frame c
  have image_ : Execution.image (start j f) = c := ite_eq_left rfl
  have runs := Exec.isolated_sound j ok
    (lawful.wf (asked := hashed j (start j f)) (Nat.lt_of_le_of_lt small (by decide)))
    (fun _ m => absurd m List.not_mem_nil) (Nat.succ_pos 0)
    (by rw [image_]; exact Exec.Code.ofBytes_for init _) (Exec.entry_rep []).toAt
    (fun _ m => m)
  exact runs _ _ (Nat.lt_succ_self _)

end Hence.Core
