import FormalEVM.Market.Liquidity.Entry
import FormalEVM.Market.Query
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
  next p 17 ⟨1203,[shares,ret],[]⟩ p.journal

def readReserve (j : State) (p : Process) (asset : Address) (shares ret : Nat) : Option Outcome :=
  let t := fetching p shares ret
  let q := Query.ready t
  let args := Balance.query p.env.owner
  if p.env.gas < 17 + Query.fee t then some ⟨j,.exception,0,p.observations⟩
  else if q.env.gas < StaticRead.fee q asset then some ⟨j,.exception,0,q.observations⟩
  else if q.journal.depth+1 > 1024 then
    Gate.rejected j (StaticRead.declined q asset [shares,ret]) 32
  else (run (StaticRead.entry q asset) (StaticRead.child q asset args)).bind
    (fun a => Gate.settle j (StaticRead.finish q asset args [shares,ret] a)
      ret [shares] (PeerCall.result a.exit).isSome 27 11)

theorem reserve (img : image p = code) (path : Gate.Linear p 17 (fetching p shares ret))
    (token : (localState p).current 0 = asset.val)
    (valid : ret ∈ EVM.jumpdests code) (j : State) :
    eval j p = readReserve j p asset shares ret := by
  let t := fetching p shares ret
  let q := Query.ready t
  have installed : image t = code := img
  have width : t.cpu.stack.length ≤ 1018 := by change 2 ≤ 1018; decide
  have a := path.trans (Query.prepare installed rfl width)
  have h : StaticRead.Site q asset (Balance.query p.env.owner) [shares,ret] :=
    Query.site installed token width
  have guard : StaticRead.WordGuard (image q) q.cpu.pc 63 := by
    rw [show image q = code from img]; exact Guards.balance
  have ok : ret ∈ EVM.jumpdests (image q) := by rw [show image q = code from img]; exact valid
  unfold readReserve
  dsimp only
  split
  · exact a.low (by assumption) j
  next high => exact (a.paid (Nat.le_of_not_lt high) j).trans (h.returnedWord guard ok j)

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

/-- Both encoded queries occupy exactly 36 bytes. CALL rounds this to
    64 bytes and copies the first returned word into the price input. -/
theorem returned {args : Bytes} {a : Outcome}
    (ran : run (StaticRead.entry p asset) (StaticRead.child p asset args) = some a)
    (len : p.cpu.memory.length = 36) (tail : List Nat) :
    let q := StaticRead.finish p asset args tail a
    image q = image p ∧ q.journal.ledger = p.journal.ledger ∧ q.cpu.memory.length = 64 ∧
      ∀ x, PeerCall.result a.exit = some x → EVM.read 32 q.cpu.memory = x := by
  refine ⟨StaticRead.image_eq ran tail,StaticRead.ledger ran tail,?_,?_⟩
  · change (StaticRead.memory p a.exit).length = 64
    rw [StaticRead.memory_length (by omega),len]; rfl
  · intro x ok
    rw [PeerCall.result_eq] at ok
    split at ok
    next valid => exact (StaticRead.copied p a.exit valid.2).trans (Option.some.inj ok)
    contradiction

end FormalEVM.Market.Liquidity
