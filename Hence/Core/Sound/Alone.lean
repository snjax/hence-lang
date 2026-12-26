import Hence.Core.Sound.Local

/-! Constructors without calls.

A creation transaction, and a creation by foreign code, runs the initcode on the full machine. If the
initcode makes no calls and creates nothing, it changes only the new account, whatever else it reads.
`Exec.alone` checks this by computation. Unlike `Exec.isolated` it allows the block time, the own
address, balances and MCOPY. A contract that one of ours creates needs `Exec.isolated` as well,
because the machine runs such a constructor on the small interpreter. -/
namespace Hence.Core
open EVM (Bytes Hash modulus)
open World hiding Bytes
open World.Calls World.Execution Storage Sound

/-- One instruction after the other, without calls, for at least this many steps or to the end. -/
def Straight [Hash] : Nat → Process → Prop
  | 0, _ => True
  | n+1, p => match step p with
    | .next q => Straight n q
    | .halt .. => True
    | .enter _ | .unsupported => False

theorem Straight.halt [Hash] {n : Nat} {p : Process} {e : Exit} {left : Nat} (h : step p = .halt e left) :
    Straight n p := by
  cases n with
  | zero => trivial
  | succ n => rw [Straight,h]; trivial

theorem Straight.next [Hash] {n : Nat} {p q : Process} (h : step p = .next q) (rest : Straight n q) :
    Straight (n+1) p := by
  rw [Straight,h]; exact rest

namespace Exec
variable [H : Hash]

theorem alone_sound {c : Code} {n : Nat} {ρ : Val} {s : Sym} {p : Process} (j : State) (closed : c.outside = none)
    (ok : alone c n s = true) (wf : ρ.WF) (path : s.holds ρ) (pos : 0 < s.vars)
    (img : c.For (Execution.image p)) (h : At ρ s p) (asked : ∀ b ∈ Storage.hashed j p, b ∈ ρ.asked) (m : Nat) :
    Straight m p := by
  induction n generalizing s ρ p m with
  | zero => contradiction
  | succ n ih =>
    have sound := step_sound h wf path (fun ne => absurd closed ne) (h.purse closed) (fun b e => asked b (Storage.hashed_here e)) img
    rw [alone] at ok
    cases m with
    | zero => trivial
    | succ m =>
    split at ok <;> rename_i act
    · rename_i cost k data
      rw [act] at sound
      cases k with
      | fault => exact .halt sound
      | returned | reverted =>
        obtain ⟨d,_,e⟩ := sound
        by_cases low : p.env.gas < d
        · rw [ite_eq_left low] at e; exact .halt e
        · rw [ite_eq_right low] at e; exact .halt e
    · rename_i q
      rw [Bool.and_eq_true] at ok
      rcases q.total ρ with f | f
      · exact ih ok.1 wf (s := s.assume (q.fact true)) (assume_holds wf path f) pos img
          (h.keep rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) asked _
      · exact ih ok.2 wf (s := s.assume (q.fact false)) (assume_holds wf path f) pos img
          (h.keep rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) asked _
    · rename_i cost guard t
      rw [act] at sound
      obtain ⟨paid,floor,cpu,k,go,pos',le,leg,at'⟩ := sound
      obtain ⟨σ,ag,wf',path',pos'',_,_,_,same,_⟩ := tidy_step (s := s.charge cost guard t) wf path pos
      by_cases low : p.env.gas < paid ∨ p.env.gas < floor ∨ cpu.stack.length > 1024
      · rw [advance,ite_eq_left low] at go; exact .halt go
      · rw [advance,ite_eq_right low] at go
        refine .next go ?_
        have less := next_lt go
        have at' : At ρ (s.charge cost guard t) (next p paid cpu k) :=
          at'.keep rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        have img' : c.For (Execution.image (next p paid cpu k)) := by
          rw [show Execution.image (next p paid cpu k) = Execution.image p from next_image go]; exact img
        exact ih ok wf' path' pos'' img' (same _ at') (fun b m => by
          rw [ag.asked]; exact asked b (Storage.hashed_next go less b m)) m
    · contradiction

end Exec

/-- The constructor makes no calls, whoever creates the contract. -/
def Package.Alone (P : Package) (init : Bytes) : Prop :=
  ∀ [Hash] {o : Order}, o.Lawful →
    (P.initcode init o).length ≤ 49152 →
    ∀ n, Straight n (start (o.entry (P.initcode init o)) (o.frame (P.initcode init o)))

/-- Checked by computation. -/
theorem Package.Alone.of_check {P : Package} {init : Bytes} {n : Nat}
    (ok : Exec.alone (Exec.Code.ofBytes init) n (Exec.birthRoute init.length).start = true) : P.Alone init := by
  intro H o lawful small m
  let c := P.initcode init o
  let j := o.entry c
  let f := o.frame c
  have image_ : Execution.image (start j f) = c := ite_eq_left rfl
  have accounts : j.ledger.state = o.world.ledger.state := o.entry_state c
  have blank : ∀ k, j.ledger.state.current o.me k = 0 := fun k => by rw [accounts,lawful.storage]
  exact Exec.alone_sound j rfl ok
    (lawful.wf (asked := hashed j (start j f)) (Nat.lt_of_le_of_lt small (by decide)))
    (Exec.birthRoute_holds blank image_ small) (Nat.succ_pos 0)
    (by rw [image_]; exact Exec.Code.ofBytes_for init _) (Exec.entry_rep _).toAt (fun _ m => m) m

end Hence.Core
