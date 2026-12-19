import FormalEVM.IR.Auto.Remote.Sequence.Core

namespace FormalEVM.IR.Auto.FrameProof.Remote.Sequence
open EVM World World.Execution DSL.Fixed
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000

variable {σ : Type} {j init : State} {f : World.Frame}  {Q : Postcondition σ}
  {p : Process} {pc d : Nat} {ret : StaticRead.Resume} {xs ws scratch : List Nat} {t : Storage.State} {req : Request}
  {resume : Reply → DSL.Fixed.Flow (Result σ)}

theorem invoke (ready : Ready j f true) (journal : t.logs = j.ledger.state.logs) (abi : readOK req)
    (ok : checkedRead (j.ledger.code f.codeAt) (jumpdests (j.ledger.code f.codeAt)) pc d ret = true)
    (small : ret.fits (32 * (encoded req ++ scratch).length)) (room : xs.length ≤ 1017)
    (reverted : resume .reverted = .fail) (malformed : resume .malformed = .fail)
    (cont : ∀ n, n < 2^256 → ∀ warm,
      At init j f Q ret.pc (ret.stack n xs) (n::(req.args++scratch)) {t with warm} (resume (.returned [n]))) :
    At init j f Q pc (argsFor req ret xs) (encoded req ++ scratch) t (.call req resume) := by
  intro p h staged
  change Handles init f Q j p.observations (.call req resume) (eval init p)
  obtain ⟨instructions,guard⟩ := Bool.and_eq_true_iff.mp ok
  let target : Address := ⟨req.target,abi.2.2.2⟩
  have site : StaticRead.Site p target (calldata req) (ret.rest xs) 28 :=
    h.callSite instructions abi.2.2.2 room
  have pcEq : p.cpu.pc = pc := by rw [h.cpu]
  rw [StaticRead.Site.resume ret site (d:=d) (by rw [h.code,pcEq];exact guard)
    (by rw [h.cpu]; simp only [payload_size]; exact small)]
  split
  · exact .exhausted
  next enough =>
    obtain ⟨locked,gate⟩ := h.protected ready rfl
    have sent : Sent j f p.observations req p target .read :=
      ⟨rfl,rfl,⟨_,_,_,_,h,journal⟩,locked,abi,Nat.le_of_not_lt enough,_,site⟩
    split
    next deep =>
      apply Handles.deep sent (by rw [←h.depth];exact deep)
      exact Handles.rejected (p:=StaticRead.declined p target (ret.rest xs)) reverted _
    next depth =>
      have fits : j.depth+1 ≤ 1024 := by rw [←h.depth];omega
      cases ran : run (StaticRead.entry p target) (StaticRead.child p target (calldata req)) with
      | none => exact .unsupported sent fits ran
      | some a =>
        apply Handles.answered sent fits ran
        · rintro ⟨d,strict⟩
          have g : Gate.Installed (p.journal.ledger.code p.env.owner) d := by
            rw [h.owner,h.ledger]; exact strict
          rw [←h.owner]
          exact StaticRead.blocked g locked ran
        · let q := StaticRead.finish p target (calldata req) (ret.rest xs) a
          change Handles init f Q j q.observations (resume (decode a.exit)) (ret.strict init q xs a.exit)
          unfold StaticRead.Resume.strict decode
          split
          next success =>
            split
            next full =>
              split
              · exact .exhausted
              · obtain ⟨_,point,coherent⟩ := h.resumed staged ran full
                exact cont _ (EVM.read_lt 32 _) _ _ point coherent
            · exact Handles.rejected malformed _
          · exact Handles.rejected reverted _

end FormalEVM.IR.Auto.FrameProof.Remote.Sequence
