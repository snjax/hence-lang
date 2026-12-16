import FormalEVM.IR.Auto.ServiceTimedAdmission
import FormalEVM.World.GatedStorage
import FormalEVM.World.GateWrites
import FormalEVM.Proof.Inventory.BootLiteral
import FormalEVM.DSL.Exchange.Liquidity.Model
import FormalEVM.DSL.Exchange.Actions
import FormalEVM.Exchange.State

/-! Paths from a service entry through cold or warm storage reads to an
    acquisition point or the common rejection block. -/
namespace FormalEVM.IR.Auto.ServiceLiquidityEntry
open EVM World.Execution DSL.Service ServiceReplay ServiceRoute

structure Cut where
  cpu : EVM.Frame
  ledger : Storage.State

/-- A single exact cost for every budget. A load can warm a slot even when
    the guard ultimately rejects. This records the full pre-revert journal. -/
def WarmPath (code : Bytes) (d : Snapshot) (a : EVM.Frame) (s : Storage.State) (z : Cut) (cap : Nat) : Prop :=
  ∃ cost ≤ cap, ∀ p : Process, image p = code → snapshot p = d → p.cpu = a →
    project p.journal p.env.owner = s → Gate.Linear p cost (applyStorage p cost z.cpu z.ledger)

namespace WarmPath
variable {c : Bytes} {d : Snapshot} {a b : EVM.Frame} {s : Storage.State}
  {g pc key cap : Nat} {z : Cut} {xs : List Nat}

theorem done : WarmPath c d a s ⟨a,s⟩ cap := by
  refine ⟨0,Nat.zero_le _,?_⟩
  intro p img snap cpu st
  rw [←st,applyStorage,patch_project]
  exact ReadPath.refl a p img snap cpu

theorem step (h : ReadPath c d a g b) (paid : g ≤ cap)
    (tail : WarmPath c d b s z (cap-g)) : WarmPath c d a s z cap := by
  obtain ⟨k,bound,tail⟩ := tail
  refine ⟨g+k,by omega,?_⟩
  intro p img snap cpu st
  have path := (h p img snap cpu).trans (tail (next p g b p.journal) img snap rfl st)
  simpa only [applyStorage,next,Nat.sub_sub] using path

theorem slot (op : (c[pc]?.getD 0).toNat = 0x54) (room : xs.length < 1024)
    (paid : 2100 ≤ cap)
    (tail : WarmPath c d ⟨pc+1,s.current key::xs,[]⟩ (s.touch key) z (cap-2100)) :
    WarmPath c d ⟨pc,key::xs,[]⟩ s z cap := by
  obtain ⟨k,bound,tail⟩ := tail
  let g := Storage.sloadCost (s.warm key)
  let b : EVM.Frame := ⟨pc+1,s.current key::xs,[]⟩
  have cold : g ≤ 2100 := by unfold g Storage.sloadCost; split <;> decide
  refine ⟨g+k,by omega,?_⟩
  intro p img snap cpu st
  have h : Gate.Linear p g (applyStorage p g b (s.touch key)) := by
    apply Gate.Linear.storage
    rw [img,cpu,st]
    exact Region.load op room
  have path := h.trans (tail (applyStorage p g b (s.touch key)) img snap rfl (project_patch _ _ _))
  rwa [applyStorage_join] at path

theorem fork {test : Prop} [Decidable test] {y n : Cut} {f j v : Nat}
    (eq : v = 0 ↔ test)
    (yes : WarmPath c d ⟨f,xs,[]⟩ s y cap) (no : WarmPath c d ⟨j,xs,[]⟩ s n cap) :
    WarmPath c d ⟨if v = 0 then f else j,xs,[]⟩ s (if test then y else n) cap := by
  by_cases p : test
  · rw [ite_eq_left p, ite_eq_left (eq.mpr p)]
    exact yes
  · rw [ite_eq_right p, ite_eq_right (mt eq.mp p)]
    exact no

theorem shl {x y : Nat} (op : (c[pc]?.getD 0).toNat = 0x1b) (room : xs.length < 1024) :
    ReadPath c d ⟨pc,x::y::xs,[]⟩ 3 ⟨pc+1,(if x < 256 then (y <<< x) % modulus else 0)::xs,[]⟩ :=
  ReadPath.one (by simp only [EVM.step,op]) ⟨by decide,room⟩

open Proof.Inventory.Boot in
theorem immediate (w n : Nat) (op : (c[pc]?.getD 0).toNat = 95+w)
    (arg : read w (c.drop (pc+1)) = n) (width : size n = w) (hi : w ≤ 32)
    (room : xs.length < 1024) :
    ReadPath c d ⟨pc,xs,[]⟩ (pushFee n) ⟨pc+1+w,n::xs,[]⟩ := by
  subst w
  apply ReadPath.pure
  apply push _ room
  simp only [literal,Region.sees,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨hi,⟨op,arg⟩,trivial⟩
end WarmPath

def lock (c : Bytes) (pc : Nat) := Region.sees c pc [.lit 1 1,.op 0x5f,.op 0x5d]

theorem acquire {c pc} (ok : lock c pc = true) : Gate.Acquire c pc := by
  simp only [lock,Region.sees,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨p,v⟩,k,t,_⟩ := ok
  exact ⟨p,v,k,t⟩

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
