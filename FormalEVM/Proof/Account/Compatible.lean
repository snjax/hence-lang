import FormalEVM.Proof.Account.Migration

namespace FormalEVM.Proof.Account
open World World.Execution
set_option maxRecDepth 5000
set_option maxHeartbeats 400000

variable {c d : DSL.Contract} {init init' rt rt' : Bytes} {prices prices' : Prices}
    {intrinsic paid fee intrinsic' paid' fee' bound gas : Nat} {slot v u : String}
    {e : DSL.Expr} {g h : Bool} {target : Address} {f : Frame}
    {j k : State} {z t : DSL.State} {a : Outcome} {data : Bytes}

private theorem transfers (source : DSL.Account.Shape c slot v u e g)
    (dest : DSL.Account.Shape d slot v u e h)
    (step : Reports c bound j z f a t) (ok : a.exit = .returned data) :
    ∃ m o n, Surface.Decodes d m (Pure.input f) ∧
      d.admits m.name
        {args := Surface.args m (Pure.input f),sender := f.sender.val,read := z,static := f.readOnly}
        [] o t ∧ o.result = .success n ∧ data = EVM.write 32 n := by
  rcases step.2.2.2 with ⟨_,_,_,fail⟩|⟨m,o,next,dec,adm,_,exit⟩
  · rw [ok] at fail
    simp at fail
  unfold Corresponds at exit
  rw [ok] at exit
  obtain ⟨rfl,n,value,reply⟩ := exit
  have identical : d.abi.functions = c.abi.functions := by
    simp only [DSL.Contract.abi,source.methods,dest.methods]; rfl
  refine ⟨m,o,n,⟨identical.symm ▸ dec.1,dec.2⟩,?_,value,reply⟩
  obtain ⟨mem,_⟩ := dec
  rw [DSL.Contract.abi,source.methods] at mem
  simp only [List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact (source.read_iff dest adm.2.1).mp adm
  · exact source.transferWrite dest adm value

private theorem compatible (model : Refines d slot rt' bound)
    (link : Linked target rt' slot k z) (loc : Direct target f)
    (single : Surface.Single d (Pure.input f))
    {m : DSL.Signature} {o : DSL.Outcome} {n : Nat}
    (dec : Surface.Decodes d m (Pure.input f))
    (adm : d.admits m.name
      {args := Surface.args m (Pure.input f),sender := f.sender.val,read := z,static := f.readOnly}
      [] o t)
    (success : o.result = .success n) (enough : bound ≤ f.gas)
    (abi : Surface.Closed d rt') :
    ∃ b, run k f = some b ∧ b.exit = .returned (EVM.write 32 n) ∧
      Linked target rt' slot b.pending t ∧ Isolated k f b ∧ b.observed = [] := by
  obtain ⟨b,last,exec,report,post⟩ := link.step loc abi model
  have isolated := report.2.2.1
  have quiet := report.1
  rcases report.2.2.2 with ⟨bad,_⟩|⟨m',out,next,dec',adm',_,exit⟩
  · exact False.elim (bad single)
  obtain ⟨_,_,unique⟩ := single
  obtain rfl := (unique _ dec).symm.trans (unique _ dec')
  obtain ⟨_,_,definition,_⟩ := model (Pure.input f) (context k f) f.gas (project k target) z m
    f.sender.isLt link.rep dec
  obtain ⟨rfl,rfl⟩ := (definition _ _).mp adm'
  obtain ⟨rfl,rfl⟩ := (definition _ _).mp adm
  unfold Corresponds at exit
  cases halt : b.exit with
  | refused => rw [halt] at exit; exact False.elim exit
  | reverted =>
    rw [halt] at exit
    have bad := exit.2.2.2
    rw [success] at bad
    cases bad
  | exception =>
    rw [halt] at exit
    have bad := exit.2.2.2.resolve_left (Nat.not_lt_of_ge enough)
    rw [success] at bad
    cases bad
  | returned =>
    rw [halt] at exit
    obtain ⟨rfl,_,value,rfl⟩ := exit
    cases success.symm.trans value
    exact ⟨_,exec,halt,post,isolated,quiet⟩

/-- Backward compatibility of the actual raw call, including trailing
    bytes, the frame sender, static bit and the full return buffer. The
    original invocation may have had any gas. No re-encoding takes place. -/
theorem Package.sameReturn (old : Package prices c init rt intrinsic paid fee)
    (fresh : Package prices' d init' rt' intrinsic' paid' fee')
    (source : DSL.Account.Shape c slot v u e g) (dest : DSL.Account.Shape d slot v u e h)
    (link : Linked target rt slot j z) (loc : Direct target f)
    (exec : run j f = some a) (ok : a.exit = .returned data)
    (enough : 22113+prices'.updateCost+fee' ≤ gas) :
    ∃ b, run (rebind j target rt') {f with gas} = some b ∧
      b.exit = .returned data ∧ b.pending.ledger.state.current = a.pending.ledger.state.current ∧
      b.observed = a.observed := by
  have single : Surface.Single c (Pure.input f) := by
    apply Surface.closed_iff.mp old.closedABI j f (loc.2 ▸ link.native) (loc.2 ▸ link.installed)
    rintro (fail|⟨_,_,fail⟩)
    · obtain rfl := Option.some.inj (exec.symm.trans fail)
      cases ok
    · obtain rfl := Option.some.inj (exec.symm.trans fail)
      cases ok
  have destSingle : Surface.Single d (Pure.input {f with gas}) := by
    have same : d.abi.functions = c.abi.functions := by
      simp only [DSL.Contract.abi,source.methods,dest.methods]; rfl
    simp only [Surface.Single,Surface.Decodes,same]
    exact single
  obtain ⟨a',_,ran,report,post⟩ := link.step loc old.closedABI (old.proofs source).2
  obtain rfl := Option.some.inj (ran.symm.trans exec)
  obtain ⟨m,o,n,dec,adm,value,rfl⟩ := transfers source dest report ok
  obtain ⟨b,runB,reply,linked,iso,quiet⟩ := compatible (f := {f with gas}) (fresh.proofs dest).2
    (link.rebound rt') loc destSingle dec adm value enough fresh.closedABI
  refine ⟨_,runB,reply,?_,quiet.trans report.1.symm⟩
  funext addr key
  by_cases away : addr ≠ f.owner ∨ key ≠ f.sender.val
  · exact (iso _ _ away).trans (report.2.2.1 _ _ away).symm
  · have ownAddr : addr = f.owner := Classical.byContradiction fun h => away (.inl h)
    have atTarget : addr = target := ownAddr.trans loc.1
    clear ownAddr
    have own : key = f.sender.val := Classical.byContradiction fun h => away (.inr h)
    subst addr key
    exact (linked.rep _ f.sender.isLt).1.trans (post.rep _ f.sender.isLt).1.symm

end FormalEVM.Proof.Account
