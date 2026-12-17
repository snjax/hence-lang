import FormalEVM.IR.Auto.ServiceTimedAdmission
import FormalEVM.IR.Auto.ServiceLiquidityPath
import FormalEVM.DSL.Exchange.Liquidity.Model
import FormalEVM.DSL.Exchange.Actions
import FormalEVM.Exchange.State

/-! Paths from a service entry through cold or warm storage reads to an
    acquisition point or the common rejection block. -/
namespace FormalEVM.IR.Auto.ServiceLiquidityEntry
open EVM World.Execution DSL.Service ServiceReplay ServiceRoute

structure Layout where
  issue : Nat
  burn : Nat
  deadline : Nat
  minimum : Nat
  common : List Guard
  funded : List Guard
  redeemed : List Guard
  issueGas : Nat
  burnGas : Nat

section
open DSL.Exchange.Full.Liquidity.Term

/-- Compare the first run of checks and require a reserve read as
    the very next action. The rest belongs to the settlement check. -/
private def beforeReserve (xs checks : List DSL.Service.Action) : Bool :=
  Conjunction.sameBlock (xs.takeWhile Conjunction.plain) checks &&
    (xs.dropWhile Conjunction.plain).head? == some readReserve

/-- Bind the initial guards to the source and compare the complete
    empty-pool branch, keeping each interaction in its original place. -/
def Layout.source (l : Layout) (p : Program) (issueName burnName : String) : Bool := Id.run do
  let some add := p.method issueName | return false
  let some remove := p.method burnName | return false
  let .branch pre test (.finish yes _) initial := add.body | return false
  let .finish withdrawal _ := remove.body | return false
  let .finish actions _ := initial | return false
  let candidate : Option Floor := (actions.takeWhile Conjunction.plain).findSome? fun
    | .rule ⟨[],.require (.le (.lit n) (.scalar "$value")) none⟩ none => some ⟨false,n⟩
    | .rule ⟨[],.require (.lt (.lit n) (.scalar "$value")) none⟩ none => some ⟨true,n⟩
    | _ => none
  let some floor := candidate | return false
  let clean := fun n (as : List DSL.Service.Action) => as.filter fun a => !(totalCheck n a)
  let actual := clean add.inputs.length pre
  let scheduled := (Guard.after l.deadline :: l.common).map Guard.demand
  return l.minimum == floor.minimum && PrefixEquiv.agrees initial (freshWith floor) &&
    decide (p.base = DSL.Exchange.program ∧
    add.inputs = issuance.inputs ∧ add.outputs = issuance.outputs ∧ add.payable = true ∧
    remove.inputs = redemption.inputs ∧ remove.outputs = redemption.outputs ∧ remove.payable = false ∧
    (actual ⊆ scheduled ∧ scheduled ⊆ actual) ∧
    Guard.value ∈ l.common ∧ test = (DSL.Expr.lit 0).lt shares ∧
    beforeReserve (clean add.inputs.length yes)
      (l.funded.map Guard.demand ++ [check (cash.sub value)]) = true ∧
    beforeReserve (clean remove.inputs.length withdrawal)
      (l.redeemed.map Guard.demand ++ [demand ((DSL.Expr.lit 0).lt shares)]) = true)
end

def linked (raw : List Nat) (deps : Imports) (l : Layout) (issueName burnName : String) : Bool :=
  match parse raw deps with
  | .error _ => false
  | .ok p => l.source p issueName burnName

def here (pc : Nat) (xs : List Nat) (s : Storage.State) : Cut := ⟨⟨pc,xs,[]⟩,s⟩

open FormalEVM.Exchange (factorySlot) in
def addition (l : Layout) (first add bad : Nat) (d : Snapshot) (s : Storage.State) : Cut :=
  let t := s.touch 1
  let f := (t.touch factorySlot).touch 0
  if s.current 1 = 0 then
    if passes d l.common ∧ l.minimum ≤ d.input.value then
      if s.current 0 ≠ 0 ∧ s.current factorySlot ≠ 0 then here first [] f else here bad [] f
    else here bad [] t
  else if passes d l.common ∧ passes d l.funded then here add [s.current 1] t
       else here bad [s.current 1] t

def removal (l : Layout) (remove bad : Nat) (d : Snapshot) (s : Storage.State) : Cut :=
  if passes d l.redeemed then
    if s.current 1 ≠ 0 then here remove [s.current 1] (s.touch 1)
    else here bad [s.current 1] (s.touch 1)
  else here bad [] s

/-- These two all-word decoders finish directly at the guard block. -/
def bound (hs : List Header) (rs : List Decoder) (name : String) (pc : Nat) (before : Option Nat) : Bool :=
  (hs.all fun h => decide (h.name = name → h.body = pc ∧ h.before = before)) &&
  rs.any fun r => decide (r.name = name ∧ r.start = pc ∧ r.finish = pc ∧ r.guards = [])

structure Paths (c : Bytes) (hs : List Header) (rs : List Decoder)
    (first add remove bad : Nat) (issueName burnName : String) (l : Layout) : Prop where
  issueBound : bound hs rs issueName l.issue (some l.deadline) = true
  burnBound : bound hs rs burnName l.burn none = true
  issue : ∀ d s, WarmPath c d ⟨l.issue,[],[]⟩ s (addition l first add bad d s) l.issueGas
  burn : ∀ d s, WarmPath c d ⟨l.burn,[],[]⟩ s (removal l remove bad d s) l.burnGas
  seedLock : Gate.Acquire c first
  addLock : Gate.Acquire c add
  removeLock : Gate.Acquire c remove

structure Certificate (raw : List Nat) (deps : Imports) (code : Bytes)
    (q : Bucket.Plan) (ts : Targets) (receiver : Nat) (hs : List Header) (rs : List Decoder)
    (first add remove : Nat) (issueName burnName : String) : Prop where
  decoded : Decoding raw deps code q ts receiver hs rs
  verified : ∃ l, linked raw deps l issueName burnName = true ∧
    Paths code hs rs first add remove (GatedBucket.rejectPC q) issueName burnName l

/-- Compose a generated continuation with a selector and ABI gate. The
    admission rejects with untouched storage, before any path-specific loads. -/
theorem enter {raw : List Nat} {deps : Imports} {code : Bytes} {q : Bucket.Plan} {ts : Targets}
    {receiver : Nat} {hs : List Header} {rs : List Decoder} {pc : Nat} {before : Option Nat}
    (a : Decoding raw deps code q ts receiver hs rs)
    {p : Program} (parsed : Translation raw deps p) {e : Endpoint} (member : e ∈ p.endpoints)
    (d : Snapshot) (hit : Region.sig d.input = tag e)
    (binding : bound hs rs e.name pc before = true)
    {s : Storage.State} {z : Cut} {fee : Nat} (body : WarmPath code d ⟨pc,[],[]⟩ s z fee) :
    ∃ h ∈ hs, h.matchesSource p ts e = true ∧ h.before = before ∧
      WarmPath code d ⟨5,[],[]⟩ s (if h.accepts d then z else here (GatedBucket.rejectPC q) [] s)
        (namedCost q hs e fee) := by
  obtain ⟨h,mem,matchH,chosen,start⟩ := a.admission.named parsed member d hit
  have name := (of_decide_eq_true (Bool.and_eq_true_iff.mp matchH).1).1
  obtain ⟨atPc,early⟩ := of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp binding).1 h mem) name
  simp only [namedCost,chosen,Option.map_some,Option.getD_some]
  refine ⟨h,mem,matchH,early,WarmPath.step start (Nat.le_add_right _ _) ?_⟩
  rw [Nat.add_sub_cancel_left]
  rw [atPc]
  split
  · exact body
  · exact WarmPath.done

end FormalEVM.IR.Auto.ServiceLiquidityEntry
