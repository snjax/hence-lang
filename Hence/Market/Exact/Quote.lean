import Hence.Market.Exact.Progress
import Hence.Market.QuoteSpec
import Hence.Market.Table

/-! Progress of static quotes over any certified local balance implementation.
    The caller can handle a failed read as well as a successful one. -/
namespace Hence.Market.Quote
open World World.Execution
set_option maxRecDepth 32000
attribute [local irreducible] run project Query.child Query.entry Query.ready Query.fee
  Query.finish Exchange.amount landing fee EVM.read

private theorem answerTotal {j p q d e n agrees ex actual}
    (h : Answered j p q d e n agrees ex actual) : ∃ o, actual = some o := by
  rw [h.2.2]
  unfold Gate.finalResult
  split <;> exact ⟨_,rfl⟩

theorem Resolution.total {j p token d e n agrees actual}
    (h : Resolution j p token d e n agrees actual)
    (leaf : Market.Exact.leaf p.journal.ledger.code token = true) : ∃ o, actual = some o := by
  obtain ⟨native,localCode⟩ := Bool.and_eq_true_iff.mp leaf
  have atCode : (Query.child p token).codeAt = token := by with_unfolding_all rfl
  obtain ⟨a,ran⟩ := Coverage.local_total (j:=Query.entry p token) (f:=Query.child p token)
    localCode (by with_unfolding_all rfl) (by rw [atCode]; simpa using native)
  unfold Resolution at h
  dsimp only at h
  split at h
  · exact ⟨_,h⟩
  split at h
  · exact ⟨_,h⟩
  have step := h.2
  split at step
  · exact answerTotal step
  rw [ran] at step
  exact answerTotal step.1

attribute [local irreducible] entry Exchange.method IR.StaticABI.Decodes route
/-- A decoded price query has a definite exit even if the balance read
    fails, the pool is locked or the caller forwards too little gas. -/
theorem total {d e} {j : State} {f : Frame} {token : Address}
    (native : Calls.precompile f.codeAt = false) (img : j.ledger.code f.codeAt = code)
    (dec : Exchange.Decodes (Exchange.quoteMethod d e) (Pure.input f))
    (asset : (project j f.owner).current 0 = token.val)
    (cash : j.ledger.balance f.owner < EVM.modulus)
    (leaf : Market.Exact.leaf j.ledger.code token = true) :
    ∃ a, run j f = some a := by
  by_cases free : j.ledger.state.transient f.owner 0 = 0
  · rw [beginFrame native img free dec]
    unfold route
    split
    · unfold Gate.rejected
      split <;> exact ⟨_,rfl⟩
    next pos =>
      split
      · exact ⟨_,rfl⟩
      have cpu := cpuEq j f d e
      rw [ite_eq_right pos] at cpu
      obtain ⟨eq,owner⟩ := entryContext j f d e
      refine Resolution.total (body (p:=entry j f d e) (d:=d) (e:=e) (token:=token) (agrees:=fun _ => True)
        ((entryImage j f d e).trans img) cpu ?_ ?_ (Exchange.amountFits f)
        (Nat.pos_of_ne_zero pos) (fun _ => trivial) j) ?_
      · rw [eq,owner]; exact asset
      · rw [eq,owner]; exact cash
      · rw [eq]; exact leaf
  · have gate : Gate.Installed (j.ledger.code f.codeAt) reject := img.symm ▸ installed
    exact ⟨_,gate.run_locked native free⟩

end Hence.Market.Quote
