import Hence.Market.Participants
import Hence.Market.Meter

/-! Forecast a call from the prefix ledger and request. The parent uses
    the verified cost model. Only entered children run the interpreter. -/
namespace Hence.Market.Replay.Next
open IR.Auto IR.Auto.ServiceReplay World World.Execution
attribute [local irreducible] run project Direct.execute
set_option maxHeartbeats 500000
set_option maxRecDepth 30000

/-- Read only the exchange metadata and LP balances used by the parent cost
    models. Other keys, including allowances, are outside this projection. -/
def projected (j : State) (f : Frame) : DSL.State
  | .scalar "token" => (project j f.owner).current 0
  | .scalar "factory" => (project j f.owner).current Exchange.factorySlot
  | .scalar "shares" => (project j f.owner).current 1
  | .field "units" a => (project j f.owner).current (LP.units a)
  | _ => 0

section
variable {live : LP.Scope} {j : State} {f : Frame} {s : DSL.State}

theorem projectedToken (h : Ready live j f s) :
    DSL.Exchange.token (projected j f) = DSL.Exchange.token s := h.rep.token

theorem projectedFactory (h : Ready live j f s) :
    DSL.Exchange.factory (projected j f) = DSL.Exchange.factory s := h.rep.factory

theorem projectedSupply (h : Ready live j f s) :
    DSL.LP.supply (projected j f) = DSL.LP.supply s := h.rep.lp.total

theorem projectedBalance (h : Ready live j f s) (a : Address) :
    DSL.LP.balance (projected j f) a.val = DSL.LP.balance s a.val := h.rep.lp.funds _ a.isLt

end

abbrev Evaluator := State → Frame → Option (Option Outcome)

/-- Shared by forecasts and input-only admission checks. -/
def eligible (who : List Nat) (owner : Address) (k : State) (i : Request) : Bool :=
  i.frame.codeAt == owner && i.frame.owner == owner && decide (i.payable k) &&
    inBook (AddressBook.pairs who) (i.credit k) i.frame

/-- Outer none declines the request. The inner option is the exact execution
    result, including none for unsupported child execution. A revert or an
    exceptional halt instead has a receipt. No minimum gas is required. -/
def runForecast (evaluate : Evaluator) (who : List Nat) (owner : Address) (k : State) (i : Request) :=
  if eligible who owner k i then
    evaluate (i.credit k) i.frame
  else none

def Forecast (evaluate : Evaluator) (who : List Nat) (owner : Address) (k : State) : Prop :=
  ∀ i r, runForecast evaluate who owner k i = some r →
    driveJournal k [i] = r.map (fun o => ([i.record k o],i.settle k o))

theorem readyOfEligible {who : List Nat} {owner : Address} {k : State} {s : DSL.State} {i : Request}
    (img : k.ledger.code owner = code) (native : World.Calls.precompile owner = false)
    (valid : DSL.Exchange.Valid s) (clean : DSL.Ambient.Clean s)
    (rep : Exchange.Represents (fun a b => (a,b) ∈ AddressBook.pairs who) (project k owner) s)
    (sep : LP.Separate (fun a b => (a,b) ∈ AddressBook.pairs who))
    (ok : eligible who owner k i = true) :
    i.payable k ∧ Ready (fun a b => (a,b) ∈ AddressBook.pairs who) (i.credit k) i.frame s := by
  simp only [eligible,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨site,own⟩,pay⟩,book⟩ := ok
  obtain ⟨bound,used⟩ := inBook.sound book
  exact ⟨pay,by rw [site,native],by rw [i.images,site,img],site.trans own.symm,
    bound,valid,clean,rep.same (by simp only [project,i.slots,own]),sep,used⟩

theorem forecasted {who : List Nat} {owner : Address} {k : State} {s : DSL.State}
    {evaluate : Evaluator}
    (img : k.ledger.code owner = code) (native : World.Calls.precompile owner = false)
    (valid : DSL.Exchange.Valid s) (clean : DSL.Ambient.Clean s)
    (rep : Exchange.Represents (fun a b => (a,b) ∈ AddressBook.pairs who) (project k owner) s)
    (sep : LP.Separate (fun a b => (a,b) ∈ AddressBook.pairs who))
    (correct : ∀ {j f r}, Ready (fun a b => (a,b) ∈ AddressBook.pairs who) j f s →
      evaluate j f = some r → run j f = r) :
    Forecast evaluate who owner k := by
  intro i r pass
  unfold runForecast at pass
  split at pass
  next ok =>
    obtain ⟨pay,ready⟩ := readyOfEligible img native valid clean rep sep ok
    have eq := correct ready pass
    cases r <;> simp [driveJournal,pay,eq]
  next => contradiction

/-- The eight named entry points in the verified dispatch table. -/
def swapRows := Operation.all.filter fun
  | .direct .. => true
  | _ => false

def swapArm (f : Frame) : Option Direct.Arm :=
  if f.data = [] then some .receive
  else match swapRows.find? (fun x => IR.Region.sig (Pure.input f) == x.row.tag) with
    | some (.direct d e send) => some (Direct.Named.arm d e send)
    | _ => none

private def evaluate (j : State) (f : Frame) : Option (Option Outcome) :=
  (swapArm f).map fun arm => Direct.execute arm j f

private theorem exactResult {live : LP.Scope} {j : State} {f : Frame} {s : DSL.State}
    {r : Option Outcome} (h : Ready live j f s) (pass : evaluate j f = some r) :
    run j f = r := by
  unfold evaluate swapArm at pass
  split at pass
  next empty => exact (h.metered.empty empty).trans (Option.some.inj pass)
  · split at pass
    next d e send found =>
      have same := List.find?_some found
      have hit := Operation.hit (x := .direct d e send) (i := Pure.input f)
        (eq_of_beq same)
      exact (h.metered.swap d e send hit).trans (Option.some.inj pass)
    next => contradiction

def swap (who : List Nat) (owner : Address) (k : State) (i : Request) :=
  runForecast evaluate who owner k i

theorem swap_selected {who : List Nat} {owner : Address} {k : State} {i : Request} {arm}
    (ok : eligible who owner k i = true) (sel : swapArm i.frame = some arm) :
    swap who owner k i = some (Direct.execute arm (i.credit k) i.frame) := by
  simp only [swap,runForecast,ok,↓reduceIte,evaluate,sel,Option.map_some]

def Swaps (who : List Nat) (owner : Address) (k : State) : Prop :=
  Forecast evaluate who owner k

theorem swaps {who : List Nat} {owner : Address} {k : State} {s : DSL.State}
    (img : k.ledger.code owner = code) (native : World.Calls.precompile owner = false)
    (valid : DSL.Exchange.Valid s) (clean : DSL.Ambient.Clean s)
    (rep : Exchange.Represents (fun a b => (a,b) ∈ AddressBook.pairs who) (project k owner) s)
    (sep : LP.Separate (fun a b => (a,b) ∈ AddressBook.pairs who)) :
    Swaps who owner k :=
  forecasted img native valid clean rep sep exactResult

end Hence.Market.Replay.Next
