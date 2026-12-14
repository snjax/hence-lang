import FormalEVM.V1.QuoteWorld
import FormalEVM.V1.QuoteDSL
import FormalEVM.V1.Entry
import FormalEVM.Proof.Independent

namespace FormalEVM.V1.Quote
open World World.Execution World.Calls DSL.Examples.V1

set_option maxRecDepth 12000
set_option maxHeartbeats 1000000

def trade (d : Direction) (buy : Bool) : Method :=
  match d, buy with
  | .aToB, false => .swapA
  | .bToA, false => .swapB
  | .aToB, true => .buyB
  | .bToA, true => .buyA

theorem trade_name (d : Direction) (buy : Bool) :
    (method (trade d buy)).name = if buy then d.buy else d.swap := by
  cases d <;> cases buy <;> rfl

def selectCost (buy : Bool) := 16 + buy.toNat

theorem tradePath (d : Direction) (buy : Bool) (i : EVM.Input) :
    EVM.Path code i (body i (trade d buy)) (selectCost buy)
      ⟨456,[d.inAsset,buy.toNat],[]⟩ := by
  have h : EVM.independentPath code 4 ⟨router.bodyPC (trade d buy),[],[]⟩ =
      some (selectCost buy,⟨456,[d.inAsset,buy.toNat],[]⟩) := by
    cases d <;> cases buy <;> decide +kernel
  have nonview : trade d buy ≠ .balanceOf := by cases d <;> cases buy <;> decide
  rw [body,ite_eq_right nonview]
  exact EVM.independent_path h i

def setupCost (d : Direction) (buy : Bool) :=
  entryCost (trade d buy) + selectCost buy

def pricing (j : State) (f : Frame) (d : Direction) (buy : Bool) :=
  point j f (setupCost d buy) ⟨456,[d.inAsset,buy.toNat],[]⟩

variable {j : State} {f : Frame} {d : Direction} {buy : Bool} {x y : Nat}

theorem beginPrice (installed : j.ledger.code f.codeAt = code)
    (free : Free j f) (ok : Decodes (trade d buy) (Pure.input f)) :
    (setupCost d buy ≤ f.gas → Path (start j f) (pricing j f d buy)) ∧
    (f.gas < setupCost d buy → eval j (start j f) = some ⟨j,.exception,0,[]⟩) := by
  let p := beginBody j f (trade d buy)
  have lead := enter installed free ok
  have path : EVM.Path (image p) (Pure.input p.env) p.cpu (selectCost buy)
      ⟨456,[d.inAsset,buy.toNat],[]⟩ := by
    rw [show image p = code from installed]
    exact tradePath d buy (Pure.input f)
  unfold setupCost
  by_cases low : f.gas < entryCost (trade d buy)
  · exact ⟨fun _ => by omega, fun _ => lead.2 low⟩
  have reached := lead.1 (Nat.le_of_not_gt low)
  have gas : p.env.gas = f.gas - entryCost (trade d buy) := rfl
  constructor
  · intro enough
    have cont := Path.pure path (by omega)
    apply reached.trans
    simpa only [next,p,beginBody,pricing,setupCost,point,Nat.sub_sub] using cont
  · intro stop
    exact reached j _ (pure_short path (by omega) j)

def cost (j : State) (f : Frame) (d : Direction) (buy : Bool) (x y : Nat) :=
  setupCost d buy + priceCost (pricing j f d buy) d buy.toNat x y

def priced (j : State) (f : Frame) (d : Direction) (buy : Bool) (x y : Nat) :=
  afterPrice (pricing j f d buy) d buy.toNat x y

theorem price (installed : j.ledger.code f.codeAt = code)
    (free : Free j f) (ok : Decodes (trade d buy) (Pure.input f))
    (slot : j.ledger.state.current f.owner 0 = reserves d x y)
    (bx : x ≤ 10^24) (by' : y ≤ 10^24) :
    (cost j f d buy x y ≤ f.gas → Path (start j f) (priced j f d buy x y)) ∧
    (f.gas < cost j f d buy x y → eval j (start j f) = some ⟨j,.exception,0,[]⟩) := by
  unfold cost
  have lead := beginPrice installed free ok
  by_cases low : f.gas < setupCost d buy
  · exact ⟨fun _ => by omega, fun _ => lead.2 low⟩
  have reached := lead.1 (Nat.le_of_not_gt low)
  have tail := route (p := pricing j f d buy) (d := d) (mode := buy.toNat)
    installed rfl slot bx by'
  have gas : (pricing j f d buy).env.gas = f.gas - setupCost d buy := rfl
  constructor
  · exact fun _ => reached.trans (tail.1 (by omega))
  · exact fun _ => reached j _ (tail.2 (by omega) j)

def Allowed (f : Frame) (buy : Bool) (x y : Nat) :=
  allowed f.owner.val f.sender.val x y buy.toNat
    (arg (Pure.input f) 4) (arg (Pure.input f) 36)

theorem priced_cpu (j : State) (d : Direction) (good : Allowed f buy x y) :
    (priced j f d buy x y).cpu =
      acceptFrame x y d.inAsset buy.toNat (arg (Pure.input f) 4) :=
  allowed_frame good

theorem priced_gas (j : State) (f : Frame) (d : Direction) (buy : Bool) (x y : Nat) :
    (priced j f d buy x y).env.gas = f.gas - cost j f d buy x y :=
  Nat.sub_sub _ _ _

/-- Shared empty-revert tail for a process with enough free stack slots. -/
theorem revert {p : Process} {stack : List Nat} (installed : image p = code)
    (cpu : p.cpu = stopped stack) (small : stack.length ≤ 1022) (entry : State) :
    eval entry p =
      if p.env.gas < 5 then some ⟨entry,.exception,0,p.observations⟩
      else some ⟨entry,.reverted [],p.env.gas-5,p.observations⟩ := by
  have lead : EVM.Path (image p) (Pure.input p.env) p.cpu 5 ⟨61,0::0::stack,[]⟩ := by
    rw [installed,cpu,stopped]
    refine EVM.Path.first (g := 1) (b := ⟨59,stack,[]⟩) (by rfl) (by simp; omega) ?_
    refine EVM.Path.first (g := 2) (b := ⟨60,0::stack,[]⟩) (by rfl) (by simp; omega) ?_
    exact EVM.Path.first (g := 2) (b := ⟨61,0::0::stack,[]⟩) (by rfl) (by simp; omega) (.refl _)
  split
  · next low => exact pure_short lead low entry
  next enough =>
    let q := next p 5 ⟨61,0::0::stack,[]⟩ p.journal
    have done := halt_pure (p := q) (revert := true) (cost := 0) (data := []) (by
      rw [show image q = code from installed]; rfl) (Nat.zero_le _)
    exact Path.pure lead (Nat.le_of_not_gt enough) entry _ (halt done entry)

/-- Rejected quotes make no external calls. All budgets below the full
    revert price report an exceptional halt with the original journal. -/
theorem rejected (native : precompile f.codeAt = false)
    (installed : j.ledger.code f.codeAt = code)
    (free : Free j f) (ok : Decodes (trade d buy) (Pure.input f))
    (slot : j.ledger.state.current f.owner 0 = reserves d x y)
    (bx : x ≤ 10^24) (by' : y ≤ 10^24) (bad : ¬ Allowed f buy x y) :
    run j f =
      if f.gas < cost j f d buy x y + 5 then some ⟨j,.exception,0,[]⟩
      else some ⟨j,.reverted [],f.gas-(cost j f d buy x y + 5),[]⟩ := by
  have lead := price installed free ok slot bx by'
  obtain ⟨stack,small,stop⟩ := denied_frame (asset := d.inAsset) bad
  have tail := revert (p := priced j f d buy x y) installed stop (by omega) j
  rw [priced_gas] at tail
  rw [run,native]
  change eval j (start j f) = _
  split
  next low =>
    by_cases first : f.gas < cost j f d buy x y
    · exact lead.2 first
    rw [ite_eq_left (by omega)] at tail
    exact lead.1 (Nat.le_of_not_gt first) j _ tail
  next enough =>
    rw [ite_eq_right (by omega),Nat.sub_sub] at tail
    exact lead.1 (by omega) j _ tail

end FormalEVM.V1.Quote
