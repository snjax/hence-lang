import FormalEVM.IR.Auto.ServiceSlotPolicy
import FormalEVM.Market.StateHistory

/-! Compute the admissible nested entries from the checked role table. This
    concerns persistent storage only. A swap can move tokens or Ether. -/
namespace FormalEVM.Market.Replay
open IR IR.Auto DSL.Exchange.Full World World.Execution Proof
open ServiceReplay ServiceReplay.ServiceRoots

def Role.preservesSlots : Role → Bool
  | .getter _ | .quote _ | .direct _ | .routed _ => true
  | .update _ | .liquidity _ => false

def Witness.preservesSlots (w : Witness) : Frame → Bool :=
  SlotPolicy.abi w.roles w.describe Role.preservesSlots true

variable {actions : List Nat} {boot body : EVM.Bytes} {base total : Nat} {w : Witness}
  {p : DSL.Service.Program} {live : LP.Scope}

theorem Checked.slotPolicy (h : Checked actions boot body base total w)
    (src : DSL.Service.Translation actions imports p) (sep : LP.Separate live) :
    SlotPolicy body (Inputs live) (fun st => ∃ s, StateAt p live st s) w.preservesSlots := by
  apply SlotPolicy.of_success h.safety src (h.stateStep src sep) StateAt.same
  intro j f s o t applied pass
  rcases applied with ⟨_,_,swap⟩ | ⟨r,mem,c,_,post⟩
  · exact swap.1.2
  obtain ⟨args,key,_⟩ := c.args
  have allowed : r.preservesSlots = true :=
    (SlotPolicy.abi_named Role.preservesSlots true h.dispatch src mem key c.hit).symm.trans pass
  cases r with
  | getter _ | quote _ | direct _ | routed _ => exact post.1.2
  | update _ | liquidity _ => cases allowed

/-- Reuse the hypotheses from Interface.Audits. The scope depends on the
    destination. No separate assumptions about root calls or their intermediate
    storage are needed. -/
theorem Checked.stableOfAdmits {d : Bundle.Item} {ds items : List Bundle.Item} {j k : State}
    {qs : List RecordedCall} {inputs : List Request} {check : Domain} {index : Address → LP.Scope}
    (h : Checked actions boot d.image base total w)
    (src : DSL.Service.Translation actions imports p) (sep : LP.Separate (index d.target))
    (net : ServiceNetwork d ds j check)
    (emptySlots : d.post.current = ({} : EVM.Storage.State).current)
    (fit : Admits items (fun u f => Inputs (index f.owner) u f) check j inputs)
    (played : driveJournal j inputs = some (qs,k))
    (children : ChildInputs d.target (Inputs (index d.target)) w.preservesSlots qs)
    (pass : safeVisits d.target w.preservesSlots qs = true) :
    Stable d.target qs := by
  have empty := DSL.Exchange.Valid.empty
  exact (h.slotPolicy src sep).stable net.root (ServiceNetwork.observe net.installed played) played
    ⟨DSL.empty,(Exchange.Represents.empty _).same (net.start.trans emptySlots),empty,
      DSL.Ambient.clean_empty,by rw [(h.program src).2]; exact empty.pre⟩ fit children pass

end FormalEVM.Market.Replay
