import Hence.Market.Route.InputProgress
import Hence.Market.NextProgress
import Hence.Market.PurchaseProgress
import Hence.Market.RouteOrderProgress

/-! Derive definite forecasts for routed orders from an audited prefix. -/
namespace Hence.Market.Replay.Next
open IR.Auto IR.Auto.ServiceReplay Proof World World.Execution
set_option maxRecDepth 32000
attribute [local irreducible] run project Route.Costed.execute

/-- Check all potential external calls for a routed order against
    the pools audited at this prefix. For a potentially live purchase,
    the peer must be separate from the source pool and input token, both
    token runtimes must be local, and the pooled ETH must fit a word.
    Exact-output orders must also cover the price query and any refund.
    Early exits need fewer premises. A pass can end in an exception. -/
def checkRouteInput (registry : Registry.Config) (roots : List Bundle.Item)
    (who : List Nat) (owner : Address) (k : State) (i : Request) : Bool :=
  (routeRow i.frame).any fun
    | .routed kind => eligible who owner k i &&
        Route.SafeInput.check registry (roots.map (·.target)) (i.credit k) i.frame kind
    | _ => false

def RouteInputs (roots : List Bundle.Item) (who : List Nat) (owner : Address) (k : State) : Prop :=
  ∀ registry i, checkRouteInput registry roots who owner k i = true →
    ∃ o, route who owner k i = some (some o) ∧
      driveJournal k [i] = some ([i.record k o],i.settle k o) ∧ Exact.Terminal (i.credit k) o

theorem routeInputs {roots : List Bundle.Item} {who : List Nat} {owner : Address} {k : State}
    (forecast : Routes who owner k)
    (valid : ∀ d ∈ roots, Route.SafeInput.Supported k d.target) :
    RouteInputs roots who owner k := by
  intro registry i pass
  unfold checkRouteInput at pass
  cases sel : routeRow i.frame with
  | none => simp [sel] at pass
  | some op =>
    rw [sel,Option.any_some] at pass
    cases op with
    | routed kind =>
      obtain ⟨ok,covered⟩ := Bool.and_eq_true_iff.mp pass
      have peers : ∀ a ∈ roots.map (·.target), Route.SafeInput.Supported (i.credit k) a := by
        intro a mem
        obtain ⟨d,present,rfl⟩ := List.mem_map.mp mem
        apply Route.SafeInput.keeping (valid d present)
        simp only [project,i.slots]
      obtain ⟨o,ran,terminal⟩ := Route.SafeInput.closed
        (live:=fun a b => (a,b) ∈ AddressBook.pairs who) peers covered
      have result : route who owner k i = some (some o) := by
        simp only [route,runForecast,ok,↓reduceIte,evaluateRoute,sel,Option.bind_some,ran]
      exact ⟨o,result,forecast i (some o) result,terminal⟩
    | _ => contradiction

/-- For the longest executable prefix, every covered pool has one audited
    state for the local and interacting methods, including quotes. -/
def AfterPrefixesAt (initial : Bundle.Item → DSL.State) (roots plan : List Bundle.Item) (creator : Address)
    (tokens : List Address) (j : State) : Prop :=
  ∀ xs, let (qs,k) := ServiceRoots.inspect plan j xs
    ∀ who, Book.ready who creator = true → Book.covers who roots tokens qs = true →
      ∀ d ∈ roots, ∃ calls s,
        ServiceRoots.Projection.Extracts d.target qs calls ∧
        Audit (fun a b => (a,b) ∈ AddressBook.pairs who) (initial d)
          (calls.map (RecordedCall.pack Exchange.Invocation.mk)) s ∧
        DSL.Exchange.Valid s ∧
        Exchange.Represents (fun a b => (a,b) ∈ AddressBook.pairs who) (project k d.target) s ∧
        Direct who d.target k s ∧ Swaps who d.target k ∧ Routes who d.target k ∧
        LiquidityCalls who d.target k ∧ Quotes who d.target k ∧
        Priced who tokens d.target k ∧ Purchases who tokens d.target k ∧
        Sales who tokens d.target k ∧ Transfers who d.target k ∧ Positions who d.target k ∧
        Changes who tokens d.target k ∧ RouteOrders who tokens d.target k ∧
        Routed who d.target k ∧ Definite who d.target k ∧ Series.Sound k (interaction who d.target k)

abbrev AfterPrefixes := AfterPrefixesAt fun _ => DSL.empty

/-- Works for both empty installations and populated factory histories.
    The identities and valid states of potential peers come from the same
    audited prefix as the source pool. -/
theorem AfterPrefixesAt.routeInputs {initial : Bundle.Item → DSL.State} {roots plan : List Bundle.Item}
    {creator : Address} {tokens : List Address} {j : State}
    (h : AfterPrefixesAt initial roots plan creator tokens j) :
    ∀ xs, let (qs,k) := ServiceRoots.inspect plan j xs
      ∀ who, Book.ready who creator = true → Book.covers who roots tokens qs = true →
        ∀ d ∈ roots, RouteInputs roots who d.target k := by
  intro xs
  have facts := h xs
  generalize ServiceRoots.inspect plan j xs = pair at facts ⊢
  obtain ⟨qs,k⟩ := pair
  intro who ready covers d mem
  obtain ⟨_,_,_,_,_,_,_,_,forecast,_⟩ := facts who ready covers d mem
  apply Next.routeInputs forecast
  intro peer present
  obtain ⟨_,s,_,_,valid,rep,_⟩ := facts who ready covers peer present
  exact ⟨_,s,rep,valid⟩

/-- Try static route admission before the existing next-receipt
    check, which may execute a whole frame. -/
def checkNextWith (registry : Registry.Config) (roots : List Bundle.Item)
    (who : List Nat) (owner : Address) (k : State) (i : Request) : Bool :=
  checkRouteInput registry roots who owner k i || checkNext who owner k i

def DefiniteWith (roots : List Bundle.Item) (who : List Nat) (owner : Address) (k : State) : Prop :=
  ∀ registry i, checkNextWith registry roots who owner k i = true →
    ∃ o, interaction who owner k i = some (some o) ∧
      driveJournal k [i] = some ([i.record k o],i.settle k o)

theorem AfterPrefixesAt.checkNextWith {initial : Bundle.Item → DSL.State}
    {roots plan : List Bundle.Item} {creator : Address} {tokens : List Address} {j : State}
    (h : AfterPrefixesAt initial roots plan creator tokens j) :
    ∀ xs, let (qs,k) := ServiceRoots.inspect plan j xs
      ∀ who, Book.ready who creator = true → Book.covers who roots tokens qs = true →
        ∀ d ∈ roots, DefiniteWith roots who d.target k := by
  intro xs
  have facts := h xs
  have fast := h.routeInputs xs
  generalize ServiceRoots.inspect plan j xs = pair at facts fast ⊢
  obtain ⟨qs,k⟩ := pair
  intro who ready covers d mem registry i pass
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,done,sound⟩ := facts who ready covers d mem
  rcases Bool.or_eq_true_iff.mp pass with ok | rest
  · obtain ⟨o,hit,ran,_⟩ := fast who ready covers d mem registry i ok
    apply sound.definite
    simp only [interaction,Series.Covers.orElse]
    exact .inr (.inr (.inr (.inl (.ofReceipt hit ran))))
  · exact done i rest

end Hence.Market.Replay.Next
