import FormalEVM.Stable.SeedPaths
import FormalEVM.Stable.Revert
import FormalEVM.Stable.View
import FormalEVM.World.StraightStorage
import FormalEVM.DSL.Guards

namespace FormalEVM.Stable.Seed
open World World.Execution World.Calls DSL.Examples.Stable

set_option maxRecDepth 12000

def Allowed (f : Frame) (s : DSL.State) :=
  f.sender.val ≠ 257 ∧ s (.scalar "shares") = 0 ∧
    0 < arg (Pure.input f) 4

instance (f : Frame) (s : DSL.State) : Decidable (Allowed f s) := by
  unfold Allowed
  infer_instance

def failed (f : Frame) (issued : Nat) :=
  EVM.flag (arg (Pure.input f) 4 = 0) ||| issued

def dest (f : Frame) (issued : Nat) :=
  if EVM.flag (f.owner.val = f.sender.val) ||| failed f issued = 0 then 338 else 54

variable {s : DSL.State} {st : EVM.Storage.State} {f : Frame} {j : State} {p : Process}

theorem unissued (rep : StorageRep st s) (h : Valid s) :
    st.current totalKey = 0 ↔ s (.scalar "shares") = 0 := by
  rw [fresh_iff rep h]
  exact ⟨by rintro rfl; rfl, fun eq => h.2.resolve_right (by omega)⟩

private theorem iszero (p : Prop) [Decidable p] : EVM.flag p = 0 ↔ ¬p := by
  by_cases h : p <;> simp [EVM.flag,h]

theorem destination (owner : f.owner.val = 257) (rep : StorageRep st s) (h : Valid s) :
    dest f (st.current totalKey) = if Allowed f s then 338 else 54 := by
  unfold dest Allowed failed
  simp only [Nat.or_eq_zero_iff,iszero,unissued rep h,owner]
  split <;> split <;> first | rfl | omega

def loadCost (st : EVM.Storage.State) := 5 + EVM.Storage.sloadCost (st.warm totalKey) + 14

def beforeAddress (f : Frame) (issued : Nat) : EVM.Frame :=
  ⟨332,[f.sender.val,failed f issued],[]⟩

def loaded (p : Process) : Process :=
  let st := project p.journal p.env.owner
  applyStorage p (loadCost st) (beforeAddress p.env (st.current totalKey)) (st.touch totalKey)

def checked (p : Process) : Process :=
  let st := project p.journal p.env.owner
  applyStorage p (loadCost st + 2 + 19) ⟨dest p.env (st.current totalKey),[],[]⟩ (st.touch totalKey)

def checkCost (p : Process) := loadCost (project p.journal p.env.owner) + 2 + 19

def prepared (j : State) (f : Frame) : Process :=
  let p := beginBody j f .seed
  next (checked p) 5 ⟨341,[0,1],[]⟩ (checked p).journal

def cost (j : State) (f : Frame) :=
  entryCost .seed + (checkCost (beginBody j f .seed) + 5)

private theorem load (installed : image p = code) (cpu : p.cpu = ⟨323,[],[]⟩) :
    Straight p (loadCost (project p.journal p.env.owner)) (loaded p) := by
  let st := project p.journal p.env.owner
  have path : EVM.Storage.Plain (image p) (Pure.input p.env) (context p.journal p.env)
      p.cpu st (loadCost st) (beforeAddress p.env (st.current totalKey)) (st.touch totalKey) := by
    rw [installed,cpu]
    have part := slot (Pure.input p.env) (context p.journal p.env) st
    exact EVM.Storage.join (EVM.Storage.join part (EVM.Storage.loadStep rfl (by simp)))
      (amounts _ _ _ _)
  exact Straight.storage (p := p) path

theorem check (installed : image p = code) (cpu : p.cpu = ⟨323,[],[]⟩) :
    Straight p (checkCost p) (checked p) := by
  let q := loaded p
  let st := project p.journal p.env.owner
  let b : EVM.Frame := ⟨333,[p.env.owner.val,p.env.sender.val,failed p.env (st.current totalKey)],[]⟩
  let r := next q 2 b q.journal
  have addr := step_address (p := q) (by rw [opcode,show image q = code from installed]; rfl)
  have qr : Straight q 2 r := Straight.single addr (by decide) (show 3 ≤ 1024 by decide)
  have branch : EVM.Storage.Plain (image r) (Pure.input r.env) (context r.journal r.env)
      r.cpu (project r.journal r.env.owner) 19 ⟨dest p.env (st.current totalKey),[],[]⟩
      (project r.journal r.env.owner) := by
    rw [show image r = code from installed]
    exact pool _ _ _ _ _ _
  have last : Straight r 19 (next r 19 ⟨dest p.env (st.current totalKey),[],[]⟩ r.journal) := by
    exact Straight.unchanged (p := r) branch
  have all := ((load installed cpu).trans qr).trans last
  simpa only [checked,loaded,checkCost,q,r,next,applyStorage,Nat.sub_sub] using all

theorem decision (rep : StorageRep (project j f.owner) s)
    (h : Valid s) (owner : f.owner.val = 257) :
    (checked (beginBody j f .seed)).cpu = ⟨if Allowed f s then 338 else 54,[],[]⟩ := by
  rw [← destination owner rep h]
  rfl

theorem ready (installed : j.ledger.code f.codeAt = code)
    (rep : StorageRep (project j f.owner) s) (h : Valid s) (owner : f.owner.val = 257)
    (good : Allowed f s) :
    Straight (beginBody j f .seed) (checkCost (beginBody j f .seed) + 5) (prepared j f) := by
  let p := beginBody j f .seed
  let q := checked p
  have entry : q.cpu = ⟨338,[],[]⟩ := by
    rw [decision rep h owner,ite_eq_left good]
  have endPath : EVM.Storage.Plain (image q) (Pure.input q.env) (context q.journal q.env)
      q.cpu (project q.journal q.env.owner) 5 ⟨341,[0,1],[]⟩ (project q.journal q.env.owner) := by
    rw [show image q = code from installed,entry]
    exact lock _ _ _
  exact (check (p := p) installed rfl).trans (Straight.unchanged (p := q) endPath)

theorem prepare (installed : j.ledger.code f.codeAt = code)
    (free : Free j f) (ok : Decodes .seed (Pure.input f))
    (rep : StorageRep (project j f.owner) s) (h : Valid s) (owner : f.owner.val = 257)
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

theorem prepared_cpu (j : State) (f : Frame) : (prepared j f).cpu = ⟨341,[0,1],[]⟩ := rfl

theorem rejected (native : precompile f.codeAt = false)
    (installed : j.ledger.code f.codeAt = code)
    (free : Free j f) (ok : Decodes .seed (Pure.input f))
    (rep : StorageRep (project j f.owner) s) (h : Valid s) (owner : f.owner.val = 257)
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
    (rep : StorageRep (project j f.owner) s) (h : Valid s) (owner : f.owner.val = 257)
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
  {args := [arg (Pure.input f) 4],sender := f.sender.val,read := s,static := f.readOnly}

private theorem seedPass {sender lots : Nat} {static : Bool} :
    seedMethod.passes {args := [lots],sender,read := s,static} = true ↔
      sender ≠ 257 ∧ s (.scalar "shares") = 0 ∧ 0 < lots := by
  simp [seedMethod,Terms.check,Terms.guard,DSL.Method.passes,DSL.Method.tests,
    List.takeWhile,DSL.Rule.isTest,DSL.Rule.test,DSL.Expr.eval]
  omega

theorem passes (f : Frame) (s : DSL.State) :
    seedMethod.passes (requestFor f s) = true ↔ Allowed f s :=
  seedPass

theorem initial (h : Valid s) (good : Allowed f s) : s = DSL.empty :=
  h.2.resolve_right (Nat.not_lt.mpr (Nat.le_of_eq good.2.1))

private theorem failedRequest {why : DSL.Failure} (pre : Valid s)
    (ran : seedMethod.execute (requestFor f s) [] = some {result := .failure why}) :
    DSL.Examples.Stable.admits "seed" (requestFor f s) [] {result := .failure why} s := by
  refine ⟨DSL.Examples.Stable.checked,by simp [requestFor,DSL.Ty.fits,f.sender.isLt],pre.1,?_⟩
  rw [seed_lookup]
  exact ⟨_,ran,rfl,rfl⟩

private theorem accepted (ok : Decodes .seed (Pure.input f)) (s : DSL.State) :
    seedMethod.toSignature.accepts (requestFor f s).args = true := ok.2.2

theorem denied (native : precompile f.codeAt = false)
    (installed : j.ledger.code f.codeAt = code)
    (free : Free j f) (ok : Decodes .seed (Pure.input f))
    (rep : StorageRep (project j f.owner) s) (h : Valid s) (owner : f.owner.val = 257)
    (bad : ¬ Allowed f s) :
    DSL.Examples.Stable.admits "seed" (requestFor f s) [] {result := .failure .empty} s ∧
    run j f = (if f.gas < cost j f then some ⟨j,.exception,0,[]⟩
      else some ⟨j,.reverted [],f.gas-cost j f,[]⟩) :=
  ⟨failedRequest h (DSL.Method.reject (accepted ok s)
      (Bool.eq_false_iff.mpr (fun p => bad ((passes _ _).mp p)))),
   rejected native installed free ok rep h owner bad⟩

theorem readonly (native : precompile f.codeAt = false)
    (installed : j.ledger.code f.codeAt = code)
    (free : Free j f) (ok : Decodes .seed (Pure.input f))
    (rep : StorageRep (project j f.owner) s) (h : Valid s) (owner : f.owner.val = 257)
    (good : Allowed f s) (ro : f.readOnly = true) :
    DSL.Examples.Stable.admits "seed" (requestFor f s) [] {result := .failure .staticViolation} s ∧
    run j f = some ⟨j,.exception,0,[]⟩ := by
  refine ⟨?_,static native installed free ok rep h owner good ro⟩
  exact failedRequest h (DSL.Method.static_reject (rs := seedMethod.rest.tail)
    (accepted ok s) ((passes _ _).mpr good) rfl ro)

end FormalEVM.Stable.Seed
