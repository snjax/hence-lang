import FormalEVM.Stable.Payment
import FormalEVM.Stable.Observed

namespace FormalEVM.Stable.Batch
open World World.Execution
set_option maxRecDepth 16000
set_option maxHeartbeats 900000

variable {p : Process} {ka kb : Token.Scope} {sa sb : DSL.State}
variable {src dst : Address} {dy : Nat} {m : Bytes}

def SwapWitness (ka kb : Token.Scope) (sa sb : DSL.State) (p q : Process)
    (src dst : Address) (dy : Nat) (m : Bytes) : Prop :=
  ∃ qa, One (debit p src m) ka sa p (locked p 1133 m) qa 72 ∧
    One (credit p dst dy m) kb sb p qa q 57

def SwapSeen (ka kb : Token.Scope) (sa sb : DSL.State) (p q : Process)
    (src dst : Address) (dy : Nat) (m : Bytes) (obs : List Observation) : Prop :=
  ∃ qa oa ob,
    (debit p src m).Record ka sa 72 (locked p 1133 m) qa oa ∧
    (credit p dst dy m).Record kb sb 57 qa q ob ∧
    obs = p.observations ++ [oa,ob]

theorem SwapWitness.seen {q : Process}
    (h : SwapWitness ka kb sa sb p q src dst dy m) :
    SwapSeen ka kb sa sb p q src dst dy m q.observations := by
  obtain ⟨qa,one,two⟩ := h
  obtain ⟨oa,ra,sa⟩ := one.observed
  obtain ⟨ob,rb,sb⟩ := two.observed
  refine ⟨qa,oa,ob,ra,rb,?_⟩
  rw [sb,sa,List.append_assoc]; rfl

/-- Debit and then credit through two distinct certified token contracts.
    The price computation's memory from byte 128 onward survives both
    calls. This rule accepts any of the six directions. -/
theorem swapDetailed (installed : image p = code) (cpu : p.cpu = ⟨1133,[0,1],m⟩)
    (pool : p.env.owner.val = 257) (scratch : Scratch src dst dy m)
    (distinct : src ≠ dst) (ownerNeSrc : p.env.owner ≠ src) (ownerNeDst : p.env.owner ≠ dst)
    (certA : (debit p src m).site.Enabled ka sa p)
    (certB : (credit p dst dy m).site.Enabled kb sb p) (R : Prop)
    (funded : R → 76000 ≤ p.env.gas ∧ p.journal.depth+1 ≤ 1024 ∧
      p.env.readOnly = false ∧ (debit p src m).Verified sa ∧ (credit p dst dy m).Verified sb) :
    (V1.Abort p ∧ ¬R) ∨ ∃ q, Path p q ∧ SwapPaid ka kb sa sb p q src dst dy m ∧
      SwapWitness ka kb sa sb p q src dst dy m ∧ (R → p.env.gas ≤ q.env.gas + 76000) := by
  have prep (h : R) : 100 ≤ p.env.gas ∧ p.env.readOnly = false :=
    ⟨Nat.le_trans (by decide) (funded h).1,(funded h).2.2.1⟩
  rcases start installed cpu (.inr rfl) (lock installed cpu (.inr rfl)) prep with
    fail|⟨lead,mutable⟩
  · exact .inl fail
  have headGas := (lock installed cpu (.inr rfl) mutable).gas
  have fundA (h : R) :
      37800 ≤ (locked p 1133 m).env.gas ∧ p.journal.depth+1 ≤ 1024 ∧
        (debit p src m).Verified sa := by
    obtain ⟨gas,depth,_,can,_⟩ := funded h
    exact ⟨by omega,depth,can⟩
  rcases pay installed pool mutable (initialSwap p m) (prepDebit installed scratch)
      (by decide) (vin scratch.aligned) certA (by simp) fundA with
    ⟨fail,no⟩|⟨qa,pathA,flowA,oneA,capA⟩
  · exact .inl ⟨fail.prev lead,no⟩
  have chainA := lead.trans pathA
  have fundB (h : R) : 37800 ≤ qa.env.gas ∧ p.journal.depth+1 ≤ 1024 ∧
      (credit p dst dy m).Verified sb := by
    obtain ⟨gas,depth,_,_,can⟩ := funded h
    have := capA h
    exact ⟨by omega,depth,can⟩
  rcases pay installed pool mutable flowA
      (prepCredit (flowA.image installed) oneA.cpu flowA.env scratch)
      (by decide) (vout scratch.aligned) certB (by change dst ∉ [src]; simp [Ne.symm distinct])
      fundB with ⟨fail,no⟩|⟨q,pathB,flowB,oneB,capB⟩
  · exact .inl ⟨fail.prev chainA,no⟩
  refine .inr ⟨q,chainA.trans pathB,⟨flowB.finish oneB ?_,mutable,flowB.gas,?_⟩,
    ⟨qa,oneA,oneB⟩,?_⟩
  · change p.env.owner ∉ [src,dst]
    simp [ownerNeSrc,ownerNeDst]
  · obtain ⟨u,ea,pa⟩ := oneA.paid q.journal (oneB.kept src distinct)
    obtain ⟨v,eb,pb⟩ := oneB.paid q.journal rfl
    exact ⟨u,v,ea,eb,qa.journal,⟨pa.child,pa.admit,pa.rep,pa.trace⟩,pb⟩
  · intro h
    have l := capA h
    have r := capB h
    omega

theorem swap (installed : image p = code) (cpu : p.cpu = ⟨1133,[0,1],m⟩)
    (pool : p.env.owner.val = 257) (scratch : Scratch src dst dy m)
    (distinct : src ≠ dst) (ownerNeSrc : p.env.owner ≠ src) (ownerNeDst : p.env.owner ≠ dst)
    (certA : (debit p src m).site.Enabled ka sa p)
    (certB : (credit p dst dy m).site.Enabled kb sb p) (R : Prop)
    (funded : R → 76000 ≤ p.env.gas ∧ p.journal.depth+1 ≤ 1024 ∧
      p.env.readOnly = false ∧ (debit p src m).Verified sa ∧ (credit p dst dy m).Verified sb) :
    (V1.Abort p ∧ ¬R) ∨ ∃ q, Path p q ∧ SwapPaid ka kb sa sb p q src dst dy m ∧
      (R → p.env.gas ≤ q.env.gas + 76000) := by
  rcases swapDetailed installed cpu pool scratch distinct ownerNeSrc ownerNeDst certA certB R funded with
    fail|⟨q,path,paid,_,limit⟩
  · exact .inl fail
  · exact .inr ⟨q,path,paid,limit⟩

end FormalEVM.Stable.Batch
