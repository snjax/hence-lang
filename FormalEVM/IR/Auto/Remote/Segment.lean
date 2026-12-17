import FormalEVM.IR.Auto.Remote.Budget
import FormalEVM.IR.Auto.Emit

/-! A local segment carries the *exact* debit at every budget as well as a
    uniform upper bound on both consumption and the threshold imposed by
    SSTORE. It leaves the continuation opaque, so the same rule applies
    before a child call, between two children and at the end of a method. -/
namespace FormalEVM.IR.Auto.FrameProof.Remote
open EVM World World.Execution

def Segment (entry : State) (p q : Process) (limit : Nat) : Prop :=
  ∃ cost need, cost ≤ need ∧ need ≤ limit ∧
    q.env.gas = p.env.gas - cost ∧ q.observations = p.observations ∧
    payment entry p = debit entry p.observations cost need (payment entry q)

variable {j entry : State} {p q r : Process} {a b : Nat}

theorem Segment.empty : Segment entry p p 0 :=
  ⟨0,0,Nat.le_refl _,Nat.le_refl _,rfl,rfl,debit.zero.symm⟩

theorem Segment.weaken (h : Segment entry p q a) (le : a ≤ b) : Segment entry p q b := by
  obtain ⟨g,n,ok,cap,rest⟩ := h
  exact ⟨g,n,ok,Nat.le_trans cap le,rest⟩

theorem Segment.join (h : Segment entry p q a) (k : Segment entry q r b) :
    Segment entry p r (a+b) := by
  obtain ⟨g,n,ok,cap,left,obs,eq⟩ := h
  obtain ⟨g',n',ok',cap',left',obs',eq'⟩ := k
  refine ⟨g+g',max n (g+n'),by omega,by omega,by omega,obs'.trans obs,?_⟩
  rw [eq,eq',obs,debit.join ok]

theorem Segment.linear (eq : ∀ gas, Gate.Linear (fund p gas) a (fund q (gas-a)))
    (gas : q.env.gas = p.env.gas-a) (obs : q.observations = p.observations) :
    Segment entry p q a := by
  refine ⟨a,a,Nat.le_refl _,Nat.le_refl _,gas,obs,?_⟩
  funext n
  simp only [payment,debit]
  split
  · exact (eq n).low (by assumption) _
  · exact (eq n).paid (Nat.le_of_not_lt (by assumption)) _

/-- A mutable local-only body can probe a free slot without holding a lock.
The logical write permission and the transient value normally coincide. Only
local segments get the independent lock bit, never a call site or transport. -/
def Within (j : State) (f : World.Frame) (held : Bool) (entry : State) (K : Process → Prop)
    (limit pc : Nat) (xs ws : List Nat) (t : Storage.State) (locked : Bool := held) :=
  ∀ p, Point j f locked pc xs ws t p → Staged j held p →
    ∃ q, Segment entry p q limit ∧ K q

variable {f : World.Frame} {held locked : Bool} {K : Process → Prop}
  {pc : Nat} {xs ws : List Nat} {t : Storage.State}

theorem Within.weaken (h : Within j f held entry K a pc xs ws t locked)
    (le : a ≤ b) : Within j f held entry K b pc xs ws t locked := by
  intro p atP stable
  obtain ⟨q,seg,k⟩ := h p atP stable
  exact ⟨q,seg.weaken le,k⟩

theorem Within.stop (h : ∀ p, Point j f locked pc xs ws t p → Staged j held p → K p) :
    Within j f held entry K 0 pc xs ws t locked :=
  fun p pt staged => ⟨p,.empty,h p pt staged⟩

theorem Within.forget {transport : Relay}
    (h : Within j f held transport.entry transport.holds a pc xs ws t) :
    ∀ p, Point j f held pc xs ws t p → Staged j held p → transport.holds p := by
  intro p atP stable
  obtain ⟨q,⟨g,_,ok,_,gas,obs,eq⟩,hq⟩ := h p atP stable
  exact transport.prepend ok gas obs eq hq

/-- Append-only memory discipline of Emit.evalFrom. -/
def emitWords (words : Nat) : EmitOp → Nat
  | .mstore => words + 1
  | _ => words

/-- Prices for the shared instruction set. A log only takes data from
    the written prefix, with no additional memory expansion. -/
def emitLimit (words : Nat) : EmitOp → Nat
  | .next op => op.maxGas
  | .store => 22100
  | .clock | .msize => 2
  | .go _ => 8
  | .log k => 375 + 375*k + 8*(32*words)
  | .logFrom k start => 375 + 375*k + 8*(32*(words-start))
  | .hashPair => 42
  | .mstore => 3 + memCost (32*words+32)
  | _ => 3

end FormalEVM.IR.Auto.FrameProof.Remote
