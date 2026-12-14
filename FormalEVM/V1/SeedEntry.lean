import FormalEVM.V1.SeedPaths
import FormalEVM.V1.Revert
import FormalEVM.V1.View
import FormalEVM.World.StraightStorage
import FormalEVM.V1.Reject

namespace FormalEVM.V1.Seed
open World World.Execution World.Calls DSL.Examples.V1

set_option maxRecDepth 12000

def Allowed (f : Frame) (s : DSL.State) :=
  f.sender.val ≠ 256 ∧ s (.scalar "shares") = 0 ∧
    0 < arg (Pure.input f) 4 ∧ 0 < arg (Pure.input f) 36

instance (f : Frame) (s : DSL.State) : Decidable (Allowed f s) := by
  unfold Allowed
  infer_instance

def failed (f : Frame) :=
  EVM.flag (arg (Pure.input f) 36 = 0) ||| EVM.flag (arg (Pure.input f) 4 = 0)

def target (f : Frame) :=
  if EVM.flag (f.owner.val = f.sender.val) ||| failed f = 0 then 297 else 58

def dest (f : Frame) (supply : Nat) := if supply = 0 then target f else 58

variable {s : DSL.State} {st : EVM.Storage.State} {f : Frame} {j : State} {p : Process}

theorem unissued (rep : StorageRep st s) (h : Reachable s) :
    st.current 1 = 0 ↔ s (.scalar "shares") = 0 := by
  rw [rep.issued,packedReserves]
  rcases shape h with rfl | ⟨_,active⟩
  · decide
  have pos := active.shares_pos
  omega

private theorem iszero (p : Prop) [Decidable p] : EVM.flag p = 0 ↔ ¬p := by
  by_cases h : p <;> simp [EVM.flag,h]

theorem destination (owner : f.owner.val = 256) (rep : StorageRep st s) (h : Reachable s) :
    dest f (st.current 1) = if Allowed f s then 297 else 58 := by
  unfold dest target Allowed failed
  simp only [Nat.or_eq_zero_iff,iszero,unissued rep h,owner]
  split <;> split <;> try split
  all_goals first | rfl | omega

def loadCost (st : EVM.Storage.State) := 3 + EVM.Storage.sloadCost (st.warm 1) + 13

def beforeAddress (f : Frame) : EVM.Frame :=
  ⟨291,[f.sender.val,failed f],[]⟩

def loaded (p : Process) : Process :=
  let st := project p.journal p.env.owner
  applyStorage p (loadCost st + 23) (beforeAddress p.env) (st.touch 1)

def checkCost (p : Process) :=
  let st := project p.journal p.env.owner
  if st.current 1 = 0 then loadCost st + 23 + 2 + 19 else loadCost st

def checked (p : Process) : Process :=
  let st := project p.journal p.env.owner
  applyStorage p (checkCost p) ⟨dest p.env (st.current 1),[],[]⟩ (st.touch 1)

def prepared (j : State) (f : Frame) : Process :=
  let p := beginBody j f .seed
  next (checked p) 5 ⟨300,[0,1],[]⟩ (checked p).journal

def cost (j : State) (f : Frame) :=
  entryCost .seed + (checkCost (beginBody j f .seed) + 5)

private theorem load (installed : image p = code) (cpu : p.cpu = ⟨275,[],[]⟩) :
    let st := project p.journal p.env.owner
    EVM.Storage.Plain (image p) (Pure.input p.env) (context p.journal p.env)
      p.cpu st (loadCost st) ⟨if st.current 1 = 0 then 281 else 58,[],[]⟩ (st.touch 1) := by
  let st := project p.journal p.env.owner
  rw [installed,cpu]
  have part := slot (Pure.input p.env) (context p.journal p.env) st
  exact EVM.Storage.join (EVM.Storage.join part (EVM.Storage.loadStep rfl (by simp)))
    (issued _ _ _ _)

/-- The early reject branch consumes only the slot read and the first jump.
    Otherwise both amount checks and the address comparison are metered. -/
theorem check (installed : image p = code) (cpu : p.cpu = ⟨275,[],[]⟩) :
    Straight p (checkCost p) (checked p) := by
  have read := load installed cpu
  dsimp only at read
  by_cases fresh : (project p.journal p.env.owner).current 1 = 0
  case neg =>
    rw [ite_eq_right fresh] at read
    simpa only [checked,checkCost,dest,ite_eq_right fresh] using Straight.storage (p := p) read
  rw [ite_eq_left fresh] at read
  let st := project p.journal p.env.owner
  have args : EVM.Storage.Plain (image p) (Pure.input p.env) (context p.journal p.env)
      ⟨281,[],[]⟩ (st.touch 1) 23 (beforeAddress p.env) (st.touch 1) := by
    rw [installed]
    exact amounts _ _ _
  let q := loaded p
  have first : Straight p (loadCost st + 23) q :=
    Straight.storage (p := p) (EVM.Storage.join read args)
  let b : EVM.Frame := ⟨292,[p.env.owner.val,p.env.sender.val,failed p.env],[]⟩
  let r := next q 2 b q.journal
  have addr := step_address (p := q) (by rw [opcode,show image q = code from installed]; rfl)
  have qr : Straight q 2 r := Straight.single addr (by decide) (show 3 ≤ 1024 by decide)
  have branch : EVM.Storage.Plain (image r) (Pure.input r.env) (context r.journal r.env)
      r.cpu (project r.journal r.env.owner) 19 ⟨target p.env,[],[]⟩
      (project r.journal r.env.owner) := by
    rw [show image r = code from installed]
    exact pool _ _ _ _ _ _
  have last : Straight r 19 (next r 19 ⟨target p.env,[],[]⟩ r.journal) := by
    exact Straight.unchanged (p := r) branch
  have all := (first.trans qr).trans last
  simpa only [checked,loaded,checkCost,dest,ite_eq_left fresh,q,r,next,applyStorage,
              Nat.sub_sub] using all

theorem decision (rep : StorageRep (project j f.owner) s)
    (h : Reachable s) (owner : f.owner.val = 256) :
    (checked (beginBody j f .seed)).cpu = ⟨if Allowed f s then 297 else 58,[],[]⟩ := by
  rw [← destination owner rep h]
  rfl

theorem ready (installed : j.ledger.code f.codeAt = code)
    (rep : StorageRep (project j f.owner) s) (h : Reachable s) (owner : f.owner.val = 256)
    (good : Allowed f s) :
    Straight (beginBody j f .seed) (checkCost (beginBody j f .seed) + 5) (prepared j f) := by
  let p := beginBody j f .seed
  let q := checked p
  have entry : q.cpu = ⟨297,[],[]⟩ := by
    rw [decision rep h owner,ite_eq_left good]
  have endPath : EVM.Storage.Plain (image q) (Pure.input q.env) (context q.journal q.env)
      q.cpu (project q.journal q.env.owner) 5 ⟨300,[0,1],[]⟩ (project q.journal q.env.owner) := by
    rw [show image q = code from installed,entry]
    exact lock _ _ _
  exact (check (p := p) installed rfl).trans (Straight.unchanged (p := q) endPath)

theorem prepare (installed : j.ledger.code f.codeAt = code)
    (free : Free j f) (ok : Decodes .seed (Pure.input f))
    (rep : StorageRep (project j f.owner) s) (h : Reachable s) (owner : f.owner.val = 256)
    (good : Allowed f s) :
    (cost j f ≤ f.gas → Path (start j f) (prepared j f)) ∧
    (f.gas < cost j f → eval j (start j f) = some ⟨j,.exception,0,[]⟩) := by
  have lead := enter installed free ok
  have tail := ready installed rep h owner good
  have gas : (beginBody j f .seed).env.gas = f.gas - entryCost .seed := rfl
  unfold cost
  by_cases low : f.gas < entryCost .seed
  · exact ⟨fun _ => by omega,fun _ => lead.2 low⟩
  have paid := lead.1 (Nat.le_of_not_gt low)
  exact ⟨fun _ => paid.trans (tail.path (by omega)),fun _ => paid j _ (tail.low (by omega) j)⟩

theorem prepared_gas (j : State) (f : Frame) :
    (prepared j f).env.gas = f.gas - cost j f := by
  change f.gas - entryCost .seed - checkCost (beginBody j f .seed) - 5 = _
  rw [Nat.sub_sub,Nat.sub_sub,cost]

theorem prepared_cpu (j : State) (f : Frame) : (prepared j f).cpu = ⟨300,[0,1],[]⟩ := rfl

theorem rejected (native : precompile f.codeAt = false)
    (installed : j.ledger.code f.codeAt = code)
    (free : Free j f) (ok : Decodes .seed (Pure.input f))
    (rep : StorageRep (project j f.owner) s) (h : Reachable s) (owner : f.owner.val = 256)
    (bad : ¬ Allowed f s) :
    run j f =
      if f.gas < cost j f then some ⟨j,.exception,0,[]⟩
      else some ⟨j,.reverted [],f.gas-cost j f,[]⟩ := by
  let p := beginBody j f .seed
  have lead := enter installed free ok
  have mid := check (p := p) installed rfl
  have stop := decision rep h owner
  rw [ite_eq_right bad] at stop
  have tail := revertEmpty (p := checked p) installed stop (by simp) j
  have gas : p.env.gas = f.gas - entryCost .seed := rfl
  rw [mid.gas,gas] at tail
  rw [run,native]
  change eval j (start j f) = _
  have fee : cost j f = entryCost .seed + (checkCost p + 5) := rfl
  split
  next low =>
    by_cases low1 : f.gas < entryCost .seed
    · exact lead.2 low1
    have path := lead.1 (Nat.le_of_not_gt low1)
    by_cases low2 : p.env.gas < checkCost p
    · exact path j _ (mid.low low2 j)
    rw [ite_eq_left (by omega)] at tail
    exact path j _ (mid.path (by omega) j _ tail)
  next enough =>
    rw [ite_eq_right (by omega),Nat.sub_sub,Nat.sub_sub,←fee] at tail
    exact lead.1 (by omega) j _ (mid.path (by omega) j _ tail)

theorem static (native : precompile f.codeAt = false) (installed : j.ledger.code f.codeAt = code)
    (free : Free j f) (ok : Decodes .seed (Pure.input f))
    (rep : StorageRep (project j f.owner) s) (h : Reachable s) (owner : f.owner.val = 256)
    (good : Allowed f s) (ro : f.readOnly = true) :
    run j f = some ⟨j,.exception,0,[]⟩ := by
  have lead := prepare installed free ok rep h owner good
  by_cases low : f.gas < cost j f
  · rw [run,native]; exact lead.2 low
  let p := prepared j f
  have stop := step_tstore_static (p := p) (k := 0) (v := 1) (stack := []) (by
    rw [opcode,show image p = code from installed]; rfl) rfl ro
  exact run_of_path native (lead.1 (Nat.le_of_not_gt low)) (halt stop j)

def requestFor (f : Frame) (s : DSL.State) : DSL.Context :=
  {args := [arg (Pure.input f) 4,arg (Pure.input f) 36],sender := f.sender.val,read := s,
   static := f.readOnly}

theorem passes (f : Frame) (s : DSL.State) :
    seedMethod.passes (requestFor f s) = true ↔ Allowed f s :=
  seed_pass

/-- The reachability invariant makes the initializer the only possible
    pre-state. There is no frontier case for a stale LP address. -/
theorem initial (h : Reachable s) (good : Allowed f s) : s = DSL.empty := by
  exact h.valid.2.resolve_right (Nat.not_lt_of_ge (Nat.le_of_eq good.2.1))

theorem success_iff {out : DSL.Outcome} {nextState : DSL.State}
    (h : Reachable s) (good : Allowed f s) (rw : f.readOnly = false) :
    let a := arg (Pure.input f) 4
    let b := arg (Pure.input f) 36
    DSL.Examples.V1.admits "seed" (requestFor f s) replies out nextState ↔
      out = (seedPlan f.sender.val a b).toOutcome ∧ nextState = seeded f.sender.val a b := by
  have okA := good.2.2.1
  have okB := good.2.2.2
  have other := good.1
  rw [initial h good,requestFor,rw]
  exact seed_iff f.sender.isLt other (EVM.read_lt 32 _) (EVM.read_lt 32 _) okA okB

theorem denied (native : precompile f.codeAt = false)
    (installed : j.ledger.code f.codeAt = code)
    (free : Free j f) (ok : Decodes .seed (Pure.input f))
    (rep : StorageRep (project j f.owner) s) (h : Reachable s) (owner : f.owner.val = 256)
    (bad : ¬ Allowed f s) :
    DSL.Examples.V1.admits "seed" (requestFor f s) [] {result := .failure .empty} s ∧
    run j f = (if f.gas < cost j f then some ⟨j,.exception,0,[]⟩
      else some ⟨j,.reverted [],f.gas-cost j f,[]⟩) :=
  ⟨seed_reject h.valid.1 f.sender.isLt (EVM.read_lt 32 _) (EVM.read_lt 32 _) bad,
   rejected native installed free ok rep h owner bad⟩

theorem readonly (native : precompile f.codeAt = false)
    (installed : j.ledger.code f.codeAt = code)
    (free : Free j f) (ok : Decodes .seed (Pure.input f))
    (rep : StorageRep (project j f.owner) s) (h : Reachable s) (owner : f.owner.val = 256)
    (good : Allowed f s) (ro : f.readOnly = true) :
    DSL.Examples.V1.admits "seed" (requestFor f s) [] {result := .failure .staticViolation} s ∧
    run j f = some ⟨j,.exception,0,[]⟩ := by
  refine ⟨?_,static native installed free ok rep h owner good ro⟩
  rw [requestFor,ro]
  exact seed_static h.valid.1 f.sender.isLt (EVM.read_lt 32 _) (EVM.read_lt 32 _) good

end FormalEVM.V1.Seed
