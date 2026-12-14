import FormalEVM.Stable.Payment

namespace FormalEVM.Stable.Batch
open World World.Execution
set_option maxRecDepth 16000
set_option maxHeartbeats 1100000

variable {p : Process} {ka kb kc : Token.Scope} {sa sb sc : DSL.State}

def SeedWitness (ka kb kc : Token.Scope) (sa sb sc : DSL.State) (p q : Process) : Prop :=
  ∃ qa qb, One (a p) ka sa p (seedStart p) qa 92 ∧
    One (b p) kb sb p qa qb 54 ∧ One (c p) kc sc p qb q 42

/-- Three ERC-20 transfers from the same sender into the pool. A failure
    in any one of them restores the original checkpoint, including logs.
    The overflow branch is certified separately by `overflow`. -/
theorem seedDetailed (installed : image p = code) (cpu : p.cpu = ⟨341,[0,1],[]⟩)
    (pool : p.env.owner.val = 257) (bound : fits (Pure.input p.env))
    (certA : (a p).site.Enabled ka sa p) (certB : (b p).site.Enabled kb sb p)
    (certC : (c p).site.Enabled kc sc p) (R : Prop)
    (funded : R → 114000 ≤ p.env.gas ∧ p.journal.depth+1 ≤ 1024 ∧
      p.env.readOnly = false ∧ (a p).Verified sa ∧ (b p).Verified sb ∧ (c p).Verified sc) :
    (V1.Abort p ∧ ¬R) ∨ ∃ q, Path p q ∧ SeedPaid ka kb kc sa sb sc p q ∧
      SeedWitness ka kb kc sa sb sc p q ∧ (R → p.env.gas ≤ q.env.gas + 114000) := by
  have prep (h : R) : 135 ≤ p.env.gas ∧ p.env.readOnly = false :=
    ⟨Nat.le_trans (by decide) (funded h).1,(funded h).2.2.1⟩
  rcases start installed cpu (.inl rfl) (fun rw => entered installed cpu rw bound) prep with
    fail|⟨lead,mutable⟩
  · exact .inl fail
  have headGas := (entered installed cpu mutable bound).gas
  have fundA (h : R) :
      37800 ≤ (seedStart p).env.gas ∧ p.journal.depth+1 ≤ 1024 ∧ (a p).Verified sa := by
    obtain ⟨gas,depth,_,can,_⟩ := funded h
    exact ⟨by omega,depth,can⟩
  rcases pay installed pool mutable (initialSeed p) (prepA installed bound) (by decide)
      va certA (by simp) fundA with ⟨fail,no⟩|⟨qa,pathA,flowA,oneA,capA⟩
  · exact .inl ⟨fail.prev lead,no⟩
  have chainA := lead.trans pathA
  have fundB (h : R) :
      37800 ≤ qa.env.gas ∧ p.journal.depth+1 ≤ 1024 ∧ (b p).Verified sb := by
    obtain ⟨gas,depth,_,_,can,_⟩ := funded h
    have := capA h
    exact ⟨by omega,depth,can⟩
  rcases pay installed pool mutable flowA (prepB (flowA.image installed) oneA.cpu flowA.env)
      (by decide) vb certB (by change (40 : Address) ∉ [30]; decide) fundB with
    ⟨fail,no⟩|⟨qb,pathB,flowB,oneB,capB⟩
  · exact .inl ⟨fail.prev chainA,no⟩
  have chainB := chainA.trans pathB
  have fundC (h : R) :
      37800 ≤ qb.env.gas ∧ p.journal.depth+1 ≤ 1024 ∧ (c p).Verified sc := by
    obtain ⟨gas,depth,_,_,_,can⟩ := funded h
    have l := capA h
    have r := capB h
    exact ⟨by omega,depth,can⟩
  rcases pay installed pool mutable flowB (prepC (flowB.image installed) oneB.cpu flowB.env)
      (by decide) vc certC (by change (50 : Address) ∉ [30,40]; decide) fundC with
    ⟨fail,no⟩|⟨q,pathC,flowC,oneC,capC⟩
  · exact .inl ⟨fail.prev chainB,no⟩
  refine .inr ⟨q,chainB.trans pathC,⟨flowC.finish oneC ?_,mutable,flowC.gas,?_⟩,
    ⟨qa,qb,oneA,oneB,oneC⟩,?_⟩
  · change p.env.owner ∉ ([30,40,50] : List Address)
    rw [show p.env.owner = 257 from Fin.ext pool]
    decide
  · have ab := oneB.kept 30 (by change (30 : Address) ≠ 40; decide)
    have ac := oneC.kept 30 (by change (30 : Address) ≠ 50; decide)
    have bc := oneC.kept 40 (by change (40 : Address) ≠ 50; decide)
    obtain ⟨u,ea,pa⟩ := oneA.paid q.journal (ac.trans ab)
    obtain ⟨v,eb,pb⟩ := oneB.paid q.journal bc
    obtain ⟨w,ec,pc⟩ := oneC.paid q.journal rfl
    exact ⟨u,v,w,ea,eb,ec,qa.journal,qb.journal,
      ⟨pa.child,pa.admit,pa.rep,pa.trace⟩,pb,pc⟩
  · intro h
    have l := capA h
    have r := capB h
    have d := capC h
    omega

theorem seed (installed : image p = code) (cpu : p.cpu = ⟨341,[0,1],[]⟩)
    (pool : p.env.owner.val = 257) (bound : fits (Pure.input p.env))
    (certA : (a p).site.Enabled ka sa p) (certB : (b p).site.Enabled kb sb p)
    (certC : (c p).site.Enabled kc sc p) (R : Prop)
    (funded : R → 114000 ≤ p.env.gas ∧ p.journal.depth+1 ≤ 1024 ∧
      p.env.readOnly = false ∧ (a p).Verified sa ∧ (b p).Verified sb ∧ (c p).Verified sc) :
    (V1.Abort p ∧ ¬R) ∨ ∃ q, Path p q ∧ SeedPaid ka kb kc sa sb sc p q ∧
      (R → p.env.gas ≤ q.env.gas + 114000) := by
  rcases seedDetailed installed cpu pool bound certA certB certC R funded with
    fail|⟨q,path,paid,_,limit⟩
  · exact .inl fail
  · exact .inr ⟨q,path,paid,limit⟩

end FormalEVM.Stable.Batch
