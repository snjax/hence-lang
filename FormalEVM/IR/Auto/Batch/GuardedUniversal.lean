import FormalEVM.IR.Auto.Batch.PairGatedSeries

/-! Start a gated proxy from a checked creation. The constructor determines
    the initial state, and the requests determine the pair-key scope. -/
namespace FormalEVM.IR.Auto.Batch.PairProxy
open EVM World.Execution DSL.Fixed FrameProof Proof.Account.Proxy ServiceReplay

attribute [local irreducible] World.Execution.run eval World.Execution.drive

variable {α β : Type} {d : Config} {left : Model α} {right : Model β} {extend : α → β}

theorem Implementations.afterCreate {peers : World.Calls.Ledger Accounts}
    {addr : World.Address} {first second rt : Bytes} {s : Storage.State}
    (code : Implementations d addr first second peers) :
    Implementations d addr first second (Creation.activate addr rt s peers {}).ledger := by
  obtain ⟨one,two,both,a,b,c,firstCode,secondCode⟩ := code
  exact ⟨one,two,both,a,b,c,(Creation.others one.symm).1.trans firstCode,
    (Creation.others two.symm).1.trans secondCode⟩

/-- For every successful creation and admissible sequence of inputs, the
    proxy produces a series starting at the DSL constructor state on the
    earlier implementation. Readiness describes external call support. -/
def GuardedUniversalFor (accepted : World.Address → State → List ServiceReplay.Request → Prop)
    (d : Config) (wrapper : Bytes) (plan : Timed.Plan) (ctor : Constructor α)
    (left : Model α) (right : Model β) (extend : α → β) : Prop :=
  ∀ (req : Creation.Request) (data rt : Bytes) (s : Storage.State) (fee : Nat)
    (peers : World.Calls.Ledger Accounts),
    let j := Creation.activate req.addr rt s peers {}
    Creation.run (wrapper ++ data) req = .created rt s fee →
    Implementations d req.addr left.code right.code peers →
    rt = d.gatedRuntime ∧ ∃ a, Timed.invoke ctor req (decode plan.types.length data) = .done a ∧
      Timed.Exact (left.slots a) s ∧
      ∀ xs, accepted req.addr j xs → apart (footprint left right xs) = true →
        ReadySeries left right extend d req.addr (footprint left right xs) j xs a →
          GatedExecutes left right extend d req.addr (footprint left right xs) j xs (.inl a)

abbrev GuardedUniversal := @GuardedUniversalFor α β (fun addr _ xs => Requests addr xs)

abbrev GuardedPayable := @GuardedUniversalFor α β PayableRequests

theorem Delivers.payableUniversal {wrapper : Bytes} {plan : Timed.Plan} {ctor : Constructor α}
    (h : Delivers left right d extend) (earlier : left.Verified)
    (installed : Timed.Verified wrapper d.gatedRuntime plan ctor left.slots
      (fun a => left.safe a ∧ left.pairs a = fun _ _ => 0)) :
    GuardedPayable d wrapper plan ctor left right extend := by
  intro req data rt s fee peers j created code
  obtain ⟨_,_,img,a,source,exactSlots,valid,good,zero⟩ := installed.deployed created
  refine ⟨img,a,source,exactSlots,?_⟩
  intro xs requests ok ready
  let ks := footprint left right xs
  obtain ⟨_,_,_,cert⟩ := earlier
  have before : Tracks left right (PairScope.scope ks) (.inl a) s := by
    refine ⟨?_, PairState.Represents.initial exactSlots zero (cert.disjoint a),valid,good,?_⟩
    · unfold Timed.Exact at exactSlots
      rw [exactSlots,overlay,List.getElem?_eq_none (Nat.le_trans (cert.disjoint a) (by decide))]
      rfl
    · rw [zero]; exact fun _ _ => (by decide : 0 < modulus)
  exact h.payableSeries (origin := a) (j := j) code.afterCreate (Creation.activated.1.trans img) ok
    (requests.inputs left right) (before.same Creation.activated.2) DSL.Fixed.History.nil ready

theorem Delivers.universal {wrapper : Bytes} {plan : Timed.Plan} {ctor : Constructor α}
    (h : Delivers left right d extend) (earlier : left.Verified)
    (installed : Timed.Verified wrapper d.gatedRuntime plan ctor left.slots
      (fun a => left.safe a ∧ left.pairs a = fun _ _ => 0)) :
    GuardedUniversal d wrapper plan ctor left right extend := by
  intro req data rt s fee peers j created code
  obtain ⟨img,a,source,exactSlots,run⟩ := h.payableUniversal earlier installed req data rt s fee peers created code
  exact ⟨img,a,source,exactSlots,fun xs requests => run xs (requests.payable j)⟩

end FormalEVM.IR.Auto.Batch.PairProxy
