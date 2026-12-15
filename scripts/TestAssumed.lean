import FormalEVM.IR.Auto.Batch.Assumed

/-! Exercise the observation boundary independently of a particular client.
Use the ordinary child frame, calldata encoder, receipt observations and
decoder. The parent fails after the read, so these checks also detect an
incorrect filter on the parent's success flag. -/
namespace TestAssumed
open FormalEVM World.Execution DSL.Fixed IR.Auto.FrameProof IR.Auto.Batch.Timed

def request (peer : World.Address) := Assumed.getter peer.val "sample" []

def law (req : Request) (x : Nat) :=
  req.target = 40 → req.method.canonical = "sample()" → x ≤ 100

def receipt (p : Process) (peer : World.Address) (exit : World.Exit) : Outcome :=
  ⟨p.journal,.exception,0,Remote.visits p peer (request peer) ⟨p.journal,exit,10,[]⟩⟩

variable (p : Process)

example : TrustedRead law p.env.owner (receipt p 40 (.returned (EVM.write 32 100))) := by
  intro obs mem
  have eq := List.mem_singleton.mp mem
  subst obs
  intro _ _ _ _ _ _ x reply _ _
  have valid : Remote.decode (.returned (EVM.write 32 100)) = .returned [100] := by decide +kernel
  change Remote.decode (.returned (EVM.write 32 100)) = _ at reply
  rw [valid] at reply
  cases reply
  exact Nat.le_refl _

-- A second observation violating the law cannot be hidden by a valid reply.
example : ¬Replies law p.env.owner
    [receipt p 40 (.returned (EVM.write 32 100)), receipt p 40 (.returned (EVM.write 32 101))] := by
  intro all
  have trusted := all _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have bad := trusted _ (List.mem_cons_self ..) rfl rfl (request 40)
    (by unfold Remote.readOK; decide +kernel) rfl rfl 101
    (show Remote.decode (.returned (EVM.write 32 101)) = .returned [101] by decide +kernel)
  exact (by decide : ¬101 ≤ 100) (bad rfl rfl)

-- The same canonical method at a different destination is outside this law.
example : TrustedRead law p.env.owner (receipt p 41 (.returned (EVM.write 32 101))) := by
  intro obs mem
  have eq := List.mem_singleton.mp mem
  subst obs
  intro _ _ _ _ addr _ _ _ target
  exact False.elim ((by decide : 40 ≠ 41) (target.symm.trans addr))

example : TrustedRead law p.env.owner (receipt p 40 (.returned [101])) := by
  intro obs mem
  have eq := List.mem_singleton.mp mem
  subst obs
  intro _ _ _ _ _ _ _ wrong
  contradiction

example : TrustedRead law p.env.owner (receipt p 40 (.reverted (EVM.write 32 101))) := by
  intro obs mem
  have eq := List.mem_singleton.mp mem
  subst obs
  intro _ _ _ _ _ _ _ wrong
  contradiction

end TestAssumed
