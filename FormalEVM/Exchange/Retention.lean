import FormalEVM.Exchange.Progress

namespace FormalEVM.Exchange
open World World.Execution
set_option maxRecDepth 18000
set_option maxHeartbeats 100000
attribute [local irreducible] amount landing prepared preparationCost Balance.entry Balance.child
  method Token.arg EVM.read IR.StaticABI.Decodes EVM.keccak Token.balanceSlot Matches

/-- Effects retained by a surrounding frame. The receipt still records
    the immediate result of a call even when an enclosing frame aborts. -/
def retain (j : State) (a : Outcome) (keep : Bool) :=
  if keep then a.finish j else j

structure Ready (scope : LP.Scope) (j : State) (owner : Address) (s : DSL.State) : Prop where
  valid : DSL.Exchange.Valid s
  clean : DSL.Ambient.Clean s
  rep : Represents scope (project j owner) s

/-- A changed ledger must be justified by a specific successful local
    transition. The complete receipt, including failed attempts, is
    separately constrained by Matches. -/
def Change (j : State) (f : Frame) (s : DSL.State) (a : Outcome) (keep : Bool)
    (next : DSL.State) : Prop :=
  ((retain j a keep).ledger = j.ledger ∧ next = s) ∨
  (keep = true ∧ ∃ m x trace, Decodes m (Pure.input f) ∧ localCall m ∧
    (∀ o u, admits s (context j f) (Pure.input f) m o u ↔ (o,u) = (⟨.success x,trace⟩,next)) ∧
    a.exit = .returned (output m x) ∧ retain j a keep = patch j f.owner (changes j f m) ∧
    LP.Emitted (context j f) (project j f.owner) trace (changes j f m).logs)

def Advances (scope : LP.Scope) (j : State) (f : Frame) (s : DSL.State) (keep : Bool) :=
  ∃ a t, run j f = some a ∧ Change j f s a keep t ∧ Ready scope (retain j a keep) f.owner t

variable {scope : LP.Scope} {j : State} {f : Frame} {s : DSL.State} {m : Method}

theorem Ready.preserve {owner : Address} {j' : State} (r : Ready scope j owner s)
    (same : j'.ledger.state.current owner = j.ledger.state.current owner) :
    Ready scope j' owner s := ⟨r.valid,r.clean,r.rep.same same⟩

private theorem sameLedger (r : Ready scope j f.owner s)
    (h : ∃ a, run j f = some a ∧ a.pending.ledger = j.ledger) (keep : Bool) :
    Advances scope j f s keep := by
  obtain ⟨a,ran,eq⟩ := h
  have same : (retain j a keep).ledger = j.ledger := by
    unfold retain Attempt.finish
    split
    · split <;> first | assumption | rfl
    · rfl
  exact ⟨a,s,ran,.inl ⟨same,rfl⟩,r.preserve (by rw [same])⟩

theorem LocalFrame.retained (localF : LocalFrame scope j f m s) (lc : localCall m)
    (ok : Decodes m (Pure.input f)) (r : Ready scope j f.owner s) (keep : Bool) :
    Advances scope j f s keep := by
  obtain ⟨out,t,spec,effect⟩ := localF
  generalize (out,t) = u at *
  cases effect with
  | failure done => exact sameLedger r (unchanged done) keep
  | staticViolation _ eq => exact sameLedger r ⟨_,eq,rfl⟩ keep
  | @success next x trace _ valid clean rep logs done =>
    obtain ⟨cost,need,_,_,eq⟩ := done
    split at eq
    · exact sameLedger r ⟨_,eq,rfl⟩ keep
    cases keep
    · exact ⟨_,s,eq,.inl ⟨rfl,rfl⟩,r⟩
    · refine ⟨_,next,eq,.inr ⟨rfl,m,x,trace,ok,lc,spec,rfl,rfl,logs⟩,valid,clean r.clean,?_⟩
      change Represents scope (project (patch j f.owner (changes j f m)) f.owner) next
      rwa [project_patch]

theorem Matches.progress (h : Matches scope j f s) (r : Ready scope j f.owner s) (keep : Bool) :
    (run j f = none ∧ Unavailable j f s) ∨ Advances scope j f s keep := by
  unfold Matches at h
  rcases h with ⟨_,denied⟩ | ⟨m,ok,_,⟨lc,localF⟩ | ⟨d,t,eq,q⟩⟩
  · exact .inr (sameLedger r (unchanged denied) keep)
  · exact .inr (localF.retained lc ok r keep)
  · have decoded := Eq.mp (congrArg (fun k => Decodes k (Pure.input f)) eq) ok
    exact (q.same decoded).imp_right fun receipt => sameLedger r receipt keep

theorem Matches.total (h : Matches scope j f s) (r : Ready scope j f.owner s)
    (reader : Known j f s) (keep : Bool) : Advances scope j f s keep := by
  rcases h.progress r keep with ⟨_,miss⟩ | done
  · exact (reader.available miss).elim
  · exact done

end FormalEVM.Exchange
