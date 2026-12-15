import FormalEVM.Market.BaseResult

/-! Storage-only projections of the full successful-call results. -/
namespace FormalEVM.Market.Replay
open World World.Execution IR IR.Auto
open Exchange (Decodes Represents Uses)

attribute [local irreducible] run project
set_option maxRecDepth 16000

variable {actions : List Nat} {boot body : EVM.Bytes} {base total : Nat} {w : Witness}
  {j : State} {f : World.Frame} {o : Outcome} {live : LP.Scope} {s : DSL.State}
  {m : Exchange.Method}

theorem Checked.getterPreserved (h : Checked actions boot body base total w)
    (mem : m ∈ GetterReplay.methods) (img : j.ledger.code f.codeAt = body)
    (native : Calls.precompile f.codeAt = false) (free : ¬ Gate.locked j f.owner)
    (decoded : Decodes m (Pure.input f)) (rep : Represents live (project j f.owner) s)
    (valid : DSL.Exchange.Valid s) (uses : Uses live (context j f) (Pure.input f) m)
    (ran : run j f = some o) (ok : o.exit.success = true) :
    (project o.pending f.owner).current = (project j f.owner).current := by
  exact (h.getterResult mem img native free decoded rep valid uses ran ok).2

theorem Checked.updatePost (h : Checked actions boot body base total w)
    (mem : m ∈ UpdateReplay.methods) (img : j.ledger.code f.codeAt = body)
    (native : Calls.precompile f.codeAt = false) (free : ¬ Gate.locked j f.owner)
    (decoded : Decodes m (Pure.input f)) (rep : Represents live (project j f.owner) s)
    (valid : DSL.Exchange.Valid s) (clean : DSL.Ambient.Clean s) (sep : LP.Separate live)
    (uses : Uses live (context j f) (Pure.input f) m)
    (ran : run j f = some o) (ok : o.exit.success = true) :
    ∃ t, (∃ n tr, Exchange.admits s (context j f) (Pure.input f) m ⟨.success n,tr⟩ t) ∧
      DSL.Exchange.Valid t ∧ DSL.Ambient.Clean t ∧ Represents live (project o.pending f.owner) t := by
  obtain ⟨t,⟨n,tr,admitted,_⟩,post⟩ := h.updateResult mem img native free decoded rep valid clean sep uses ran ok
  exact ⟨t,⟨n,tr,admitted⟩,post⟩

theorem Checked.quotePreserved (h : Checked actions boot body base total w)
    {r : QuoteReplay.Route} {token : Address}
    (mem : r ∈ w.quotes) (img : j.ledger.code f.codeAt = body)
    (native : Calls.precompile f.codeAt = false)
    (hit : Region.sig (Pure.input f) = EVM.methodID r.method.toSignature.canonical)
    (asset : (project j f.owner).current 0 = token.val) (eth : j.ledger.balance f.owner < EVM.modulus)
    (ran : run j f = some o) (ok : o.exit.success = true) :
    (project o.pending f.owner).current = (project j f.owner).current := by
  unfold project
  exact congrArg (fun ledger => ledger.state.current f.owner)
    (h.quoteLedger mem img native hit asset eth ran ok)

end FormalEVM.Market.Replay
