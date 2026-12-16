import FormalEVM.IR.Auto.ServiceRouteGas
import FormalEVM.IR.Auto.ServiceRouteTiming

/-! Bind generated route gas limits to exactly the path used for settlement.
    The meter may depend on all inputs and on the result of the kernel.
    No price is inferred from an execution sample. -/
namespace FormalEVM.IR.Auto
open EVM World.Execution
open World hiding Bytes

theorem ServiceReplay.TimedPath.meter {code m : Bytes} {d : Snapshot} {src : EVM.Frame}
    {ok : Bool} {finish reject cost : Nat} {xs : List Nat}
    (path : TimedPath code d src (ok = true) finish reject xs cost m) :
    ∃ fee ≤ cost, CheckedPath.Metered code d src ok ⟨finish,xs,m⟩ reject fee := by
  unfold TimedPath at path
  by_cases h : ok = true
  · rw [ite_eq_left h] at path
    exact ⟨cost,Nat.le_refl _,by rw [CheckedPath.Metered,ite_eq_left h]; exact path⟩
  · rw [ite_eq_right h] at path
    obtain ⟨g,le,ys,room,steps⟩ := path
    exact ⟨g,le,by rw [CheckedPath.Metered,ite_eq_right h]; exact ⟨ys,room,steps⟩⟩

namespace ServiceRouteSettlement
open ServiceRoutes ServiceReplay

def Capped (fee : Fee) (cost : Nat) : Prop :=
  ∀ d price quote peer to m, fee d price quote peer to m ≤ cost

theorem cappedPaths {code : Bytes} {reject collect cost : Nat} {sites : Settlements} {r : Hop}
    (priced : pricedAt r code reject collect (sites r.exact) cost) :
    ∃ fee, Paths code reject collect sites r fee ∧ Capped fee cost := by
  have bound (d : Snapshot) (price quote : Nat) (peer recipient : Address) (m : Bytes) :
      ∃ g ≤ cost, Region.sig d.input = ServiceRoute.tag r.endpoint →
        CheckedPath.Metered code d
          ⟨(sites r.exact).price,stack r.exact price quote peer recipient,m⟩
          (accepts r d price quote) (target d sites collect r.exact price quote peer recipient m)
          reject g := by
    by_cases hit : Region.sig d.input = ServiceRoute.tag r.endpoint
    · have path := priced d hit price quote peer.val recipient.val m
      unfold target
      simp only [hit, true_implies]
      apply TimedPath.meter
      cases kind : r.exact <;> rw [kind] at path <;> exact path
    · exact ⟨0,Nat.zero_le _,fun h => False.elim (hit h)⟩
  exact ⟨fun d x y a b m => (bound d x y a b m).choose,
    fun d x y a b m => (bound d x y a b m).choose_spec.2,
    fun d x y a b m => (bound d x y a b m).choose_spec.1⟩

end ServiceRouteSettlement

namespace ServiceRouteGas
open ServiceRoutes ServiceReplay ServiceSwapGas
open ServiceQuotes (ChildBudget)
set_option maxRecDepth 16000
set_option maxHeartbeats 650000

structure Budgets where
  token : Limits := {}
  factory : ChildBudget := none
  quote : ChildBudget := none
  payment : ChildBudget := none

/-- A cap on total spend is enabled only if every active role has a
    budget. No grant is inferred from the mere existence of an ABI. -/
def Budgets.policy (a : Budgets) (r : Hop) : Limits :=
  if a.payment.isSome ∧ (r.lookup = true → a.factory.isSome) ∧
      (r.exact = .output → a.quote.isSome)
  then a.token else {a.token with query := none}

theorem Budgets.bounded (a : Budgets) (r : Hop) :
    (a.policy r).bounded ↔ a.token.bounded ∧ a.payment.isSome ∧
      (r.lookup = true → a.factory.isSome) ∧ (r.exact = .output → a.quote.isSome) := by
  unfold Budgets.policy
  split
  · rename_i h
    exact ⟨fun x => ⟨x,h⟩,fun x => x.1⟩
  · rename_i h
    exact ⟨fun x => (by cases x.1),fun x => (h x.2).elim⟩

def suffix (r : Hop) (a : Budgets) (reject exit limit logs : Nat) :=
  let c := a.policy r
  let tail := limit + ServicePeerGas.budget c a.payment logs
  match r.exact with
  | .input => inputCost c reject exit tail
  | .output => outputCost c a.quote reject exit tail

/-- Only the target selected by calldata or the first (registry) response
    is subject to the payment and price constraints. A missing outcome
    never discharges an obligation about a completed run. -/
def Selected (r : Hop) (d : Snapshot) (peer : Address) (o : Outcome) : Prop :=
  if r.lookup then
    ∃ x xs, o.observed = x :: xs ∧ x.kind = .staticCall ∧ StaticRead.answer x.exit = some peer.val
  else peer.val = r.target d

def Meters (r : Hop) (d : Snapshot) (a : Budgets) (result : Option Outcome) : Prop :=
  ∀ o, result = some o → ∀ peer, Selected r d peer o →
    ServicePeerGas.Metered a.payment peer result ∧
    (r.exact = .output → ServiceStaticGas.Metered a.quote peer result)

theorem unmetered (r : Hop) (d : Snapshot) (result : Option Outcome) :
    Meters r d {} result :=
  fun _ _ peer _ => ⟨ServicePeerGas.unmetered peer _,fun _ => ServiceStaticGas.unmetered peer _⟩

variable {code : Bytes} {sites : Sites} {j : State} {f : World.Frame}
  {r : Hop} {t peer to : Address} {p : Process} {a : Budgets}

theorem selectedPeer (ready : Ready code sites j f r t peer to p)
    (meter : Meters r (snapshot (start j f)) a (eval j p)) :
    ServicePeerGas.Metered a.payment peer (eval j p) ∧
    (r.exact = .output → ServiceStaticGas.Metered a.quote peer (eval j p)) := by
  cases ran : eval j p with
  | none => exact ⟨fun _ h => by contradiction,fun _ _ h => by contradiction⟩
  | some o =>
    rw [ran] at meter
    apply meter o rfl peer
    unfold Selected
    split
    · rename_i lookup
      have recorded := ready.observed
      rw [Observed,ite_eq_left lookup] at recorded
      obtain ⟨q,target,asset,reply,_,_,_,_,_,answer,obs⟩ := recorded
      have same : Gate.Interval p p :=
        ⟨rfl,Gate.Intact.refl _ _,[],(List.append_nil _).symm,by simp⟩
      obtain ⟨xs,ys,trace,_⟩ := same.trace ran
      rw [obs] at trace
      exact ⟨_,_,trace,rfl,answer⟩
    · rename_i h
      rw [← ready.snap]
      exact ready.direct (by simpa using h)

end ServiceRouteGas
end FormalEVM.IR.Auto
