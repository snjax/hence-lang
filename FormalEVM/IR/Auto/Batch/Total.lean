import FormalEVM.IR.Auto.Batch.History
import FormalEVM.World.CodeLocal

/-! A local contract always produces an EVM receipt even for unknown
selectors, locked reads, static writes or insufficient gas. The source
proof and the existence proof concern exactly the same execution. -/
namespace FormalEVM.IR.Auto
open EVM World.Execution DSL.Fixed Coverage
variable {σ : Type} {j : State} {f : World.Frame} {p : Bucket.Plan}
    {ds : List (Endpoint σ)} {gs : List (Group σ)} {encode : σ → List Nat} {a : σ}

namespace Coverage

def localOnly (gs : List (Group σ)) := gs.all fun g => !g.mode.calls

theorem Charge.existsReceipt {t : State} {exit : World.Exit} {cost need : Nat}
    (h : Charge j f t exit cost need) : ∃ o, run j f = some o :=
  ⟨_,h.2 f.gas⟩

theorem Metered.existsReceipt {acts : Bool} {prog : Flow (DSL.Fixed.Result σ)}
    (h : Metered j f acts prog) : ∃ o, run j f = some o := by
  cases h with
  | staticViolation _ _ failure => exact ⟨_,failure⟩
  | returned _ _ bill | rejected bill | explained _ bill =>
    obtain ⟨_,_,charge⟩ := bill
    exact charge.existsReceipt

theorem Classification.localReceipt (h : Classification p ds gs encode j a f)
    (pureCode : localOnly gs = true) : ∃ o, run j f = some o := by
  cases h with
  | busy _ bill | unknown _ _ bill | malformed _ _ _ _ bill => exact bill.existsReceipt
  | selected _ _ _ _ group _ receipt =>
    have localGroup := List.all_eq_true.mp pureCode _ group
    exact (receipt.metered (by simpa using localGroup)).existsReceipt

end Coverage

namespace Batch.Timed

variable {init rt : Bytes} {plan : Plan} {ctor : Constructor σ} {inv : σ → Prop}
    {events : List Event} {ready : σ → Storage.State → Prop}

def Total (init rt : Bytes) (plan : Plan) (ctor : Constructor σ)
    (encode : σ → List Nat) (inv : σ → Prop) (router : Bucket.Plan) (ds : List (Endpoint σ))
    (groups : List (Group σ)) (ready : σ → Storage.State → Prop) :=
  ∀ {r : Creation.Request} {data code : Bytes} {s : Storage.State} {fee : Nat}
      (peers : World.Calls.Ledger Accounts) (op : Opening) (calls : List Invocation),
    Creation.run (init ++ data) r = .created code s fee →
    World.Calls.precompile r.addr = false →
    (∀ i ∈ calls, Direct r.addr i.frame) →
    ∃ receipts final, series calls (Creation.activate r.addr code s peers op) = some (receipts, final) ∧
      r.value = 0 ∧ plan.acceptsLength data.length ∧ code = rt ∧
      ∃ a b, invoke ctor r (decode plan.types.length data) = .done a ∧
        Exact (encode a) s ∧ inv a ∧
        Explains (Online r.addr rt ready) (StrictStep router ds groups encode) calls
          (Creation.activate r.addr code s peers op) a receipts final b ∧
        Online r.addr rt ready final b ∧ DSL.Fixed.History ds a b ∧
        Exact (encode b) (project final r.addr) ∧ final.ledger.state.transient r.addr 0 = 0

/-- Lift receipt existence from any established state, including a migrated
    state that did not come from the replacement constructor. -/
theorem Certified.historyOfReceipts (v : Certified init rt plan ctor encode inv p events ds gs ready)
    {addr : World.Address} {calls : List Invocation}
    (online : Online addr rt ready j a) (native : World.Calls.precompile addr = false)
    (direct : ∀ i ∈ calls, Direct addr i.frame)
    (produces : ∀ {j : State} {f : World.Frame} {a : σ}, j.ledger.code f.codeAt = rt →
      World.Calls.precompile f.codeAt = false → f.codeAt = f.owner →
      ready a (project j f.owner) → ∃ o, World.Execution.run j f = some o) :
    ∃ receipts final b, series calls j = some (receipts,final) ∧
      Explains (Online addr rt ready) (StrictStep p ds gs encode) calls j a receipts final b ∧
      Online addr rt ready final b :=
  explainSeries (step := StrictStep p ds gs encode)
    (fun h _ => ⟨h.1,v.closed.openTxn h.2 rfl⟩) (by
      intro j z f h own
      obtain ⟨o,actual⟩ := produces (j := j) (f := f)
        (own.1.symm ▸ h.1) (own.1.symm ▸ native) (own.1.trans own.2.symm) (own.2.symm ▸ h.2)
      obtain ⟨b,step,post⟩ := v.runtime.strictNext v.supplied v.closed h own actual
      exact ⟨o,b,actual,step,post⟩) online direct

private theorem Certified.totalOfReceipts (v : Certified init rt plan ctor encode inv p events ds gs ready)
    (produces : ∀ {j : State} {f : World.Frame} {a : σ}, j.ledger.code f.codeAt = rt →
      World.Calls.precompile f.codeAt = false → f.codeAt = f.owner →
      ready a (project j f.owner) → ∃ o, World.Execution.run j f = some o) :
    Total init rt plan ctor encode inv p ds gs ready := by
  intro r data code s fee peers op calls deployed native direct
  obtain ⟨_,_,img,a,_,slots,valid,good⟩ := v.constructor.deployed deployed
  obtain ⟨image,current⟩ := Creation.activated (addr := r.addr) (code := code) (s := s)
    (peers := peers) (opening := op)
  have online : Online r.addr rt ready (Creation.activate r.addr code s peers op) a :=
    ⟨image.trans img,v.closed.openTxn (v.establish good slots.fits valid) current⟩
  obtain ⟨_,_,_,ran,_⟩ := v.historyOfReceipts online native direct produces
  exact ⟨_,_,ran,v.lifetime deployed direct ran⟩

theorem Certified.total (v : Certified init rt plan ctor encode inv p events ds gs ready)
    (pureCode : localOnly gs = true) : Total init rt plan ctor encode inv p ds gs ready :=
  v.totalOfReceipts fun image native own initial =>
    (v.runtime.classify v.supplied image native own initial).localReceipt pureCode

/-- A sequence certificate can describe local guards and typed reverts.
Scanning the linked runtime discharges receipt existence independently of
the group modes. The same certified transitions still explain each receipt. -/
theorem Certified.totalScanned (v : Certified init rt plan ctor encode inv p events ds gs ready)
    (quiet : World.Execution.Coverage.localOnly rt = true) :
    Total init rt plan ctor encode inv p ds gs ready :=
  v.totalOfReceipts fun image native _ _ =>
    World.Execution.Coverage.local_total quiet image native

end Batch.Timed
end FormalEVM.IR.Auto
