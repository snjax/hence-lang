import FormalEVM.Market.Layout
import FormalEVM.Market.Liquidity.Entry
import FormalEVM.Market.QueryReturn
import FormalEVM.Market.FindReturn

/-! Bind the first external read to the actual storage slots, calls and
    continuations. Failed checks revert the whole caller's journal. -/
namespace FormalEVM.Market.Liquidity
open World World.Execution
set_option maxRecDepth 20000
set_option maxHeartbeats 500000

variable {p : Process} {asset factory : Address} {shares ret : Nat}

def lookupFee (p : Process) := 5 + loaded (localState p) 0 + 11

def lookup (p : Process) : Process :=
  let s := localState p
  applyStorage p (lookupFee p) ⟨1445,[s.current 0,1568],[]⟩ (s.touch 0)

theorem lookupPath (img : image p = code) (cpu : p.cpu = ⟨1559,[],[]⟩) :
    Gate.Linear p (lookupFee p) (lookup p) := by
  let s := localState p
  have a := EVM.Storage.join (Paths.lookup (input p) (environment p) s)
    (IR.Region.load (pc := 1563) rfl (by decide))
  have b := EVM.Storage.join a (Paths.find (input p) (environment p) (s.touch 0)
    (s.current 0) 1568)
  rw [← img,← cpu] at b
  exact Gate.Linear.storage b

theorem registry (img : image p = code) (cpu : p.cpu = ⟨1559,[],[]⟩)
    (token : (localState p).current 0 = asset.val)
    (slot : (localState p).current Find.slot = factory.val) (j : State) :
    let q := lookup p
    eval j p = if p.env.gas < lookupFee p then some ⟨j,.exception,0,p.observations⟩
      else if q.env.gas < Find.fee q then some ⟨j,.exception,0,q.observations⟩
      else Find.invoke j (Find.ready q asset 1568 []) factory asset 1568 [] := by
  have path := lookupPath img cpu
  dsimp only
  split
  · exact path.low (by assumption) j
  next h =>
    rw [path.paid (Nat.le_of_not_lt h) j]
    have valid : 1568 ∈ EVM.jumpdests code := by rw [destinations]; decide
    apply Find.checked (show image (lookup p) = code from img) rfl _ _ (by decide) valid j
    · change [(localState p).current 0,1568] = [asset.val,1568]
      rw [token]
    · change (project (patch p.journal p.env.owner ((localState p).touch 0))
        p.env.owner).current Find.slot = factory.val
      rw [project_patch]; exact slot

def fetching (p : Process) (shares ret : Nat) : Process :=
  next p 17 ⟨Layout.query,[shares,ret],[]⟩ p.journal

def readReserve (j : State) (p : Process) (asset : Address) (shares ret : Nat) : Option Outcome :=
  let t := fetching p shares ret
  if p.env.gas < 17 then some ⟨j,.exception,0,p.observations⟩
  else if t.env.gas < Query.fee t then some ⟨j,.exception,0,t.observations⟩
  else Query.invoke j t asset shares ret []

theorem reserve (img : image p = code) (path : Gate.Linear p 17 (fetching p shares ret))
    (token : (localState p).current 0 = asset.val)
    (valid : ret ∈ EVM.jumpdests code) (j : State) :
    eval j p = readReserve j p asset shares ret := by
  let t := fetching p shares ret
  have installed : image t = code := img
  unfold readReserve
  dsimp only
  split
  · exact path.low (by assumption) j
  next high =>
    exact (path.paid (Nat.le_of_not_lt high) j).trans
      (Query.checked installed rfl (x:=shares) (xs:=[]) rfl token (by decide) valid j)

theorem reserveAdd (img : image p = code) (cpu : p.cpu = ⟨1612,[shares],[]⟩)
    (token : (localState p).current 0 = asset.val) (j : State) :
    eval j p = readReserve j p asset shares 1620 :=
  reserve img (plain img cpu (Paths.addQuery _ _ _ shares)) token
    (by rw [destinations]; decide) j

theorem reserveRemove (img : image p = code) (cpu : p.cpu = ⟨1821,[shares],[]⟩)
    (token : (localState p).current 0 = asset.val) (j : State) :
    eval j p = readReserve j p asset shares 1829 :=
  reserve img (plain img cpu (Paths.removeQuery _ _ _ shares)) token
    (by rw [destinations]; decide) j

end FormalEVM.Market.Liquidity
