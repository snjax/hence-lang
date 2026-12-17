import FormalEVM.IR.Auto.ServiceJournal
import FormalEVM.Proof.Account.Proxy.Activate
import FormalEVM.World.Metered

/-! Execute the two-image proxy from the code ledger. Keep the delegate
    result before the parent commits it, including failed and discarded
    frames. Large return buffers are outside this optimization. -/
namespace FormalEVM.IR.Auto.ProxyJournal
open World World.Execution Proof.Account.Proxy ServiceReplay

set_option maxHeartbeats 300000
set_option maxRecDepth 3500
attribute [local irreducible] run eval drive

/-- The relay has a separate gas check after its child returns. On failure
    it keeps the observation, but reverts the entire outer frame. -/
def relay (d : Config) (j : State) (f : Frame) (a : Outcome) : Outcome :=
  let p := resume (ticket d j f) a
  if a.exit.success then accepted j p.journal p.returnData p.env.gas p.observations
  else denied j p.env.gas p.observations (if d.wide then p.returnData else [])

inductive Route where
  | admin
  | short
  | deep
  | delegated (a : Outcome)

def Route.result (d : Config) (j : State) (f : Frame) : Route → Outcome
  | .admin => adminReceipt d j f
  | .short => ⟨j,.exception,0,[]⟩
  | .deep => denied j (budget d j f) []
  | .delegated a => relay d j f a

def route (d : Config) (j : State) (f : Frame) : Option Route :=
  if EVM.read 4 f.data = selector then some .admin
  else if f.gas < prepareFee j f + fee d j f then some .short
  else if 1024 ≤ j.depth then some .deep
  else do
    let a ← run (ticket d j f).entry (child d j f)
    if (Calls.data a.exit).length ≤ d.width then some (.delegated a) else none

variable {d : Config} {j : State} {f : Frame} {a : Outcome} {r : Route}

theorem entered (h : route d j f = some (.delegated a)) :
    EVM.read 4 f.data ≠ selector ∧ run (ticket d j f).entry (child d j f) = some a ∧
    (Calls.data a.exit).length ≤ d.width := by
  unfold route at h
  split at h
  · cases h
  rename_i ordinary
  split at h
  · cases h
  split at h
  · cases h
  cases body : run (ticket d j f).entry (child d j f) with
  | none => rw [body] at h; cases h
  | some out =>
    rw [body] at h
    change (if (Calls.data out.exit).length ≤ d.width then some (Route.delegated out) else none) = some (.delegated a) at h
    split at h
    · cases h; exact ⟨ordinary,rfl,by assumption⟩
    · contradiction

theorem runs (proxy : j.ledger.code f.codeAt = d.runtime)
    (native : Calls.precompile f.codeAt = false)
    (h : route d j f = some r) : run j f = some (r.result d j f) := by
  unfold route at h
  split at h
  next hit => cases h; exact adminRun native proxy hit
  next ordinary =>
    have setup := prepare ordinary proxy
    split at h
    next low =>
      cases h
      by_cases early : f.gas < prepareFee j f
      · exact run_of_path native (.refl _) (setup.low early j)
      have stop := delegateStep proxy
      rw [ite_eq_left (by omega)] at stop
      exact run_of_path native (setup.path (show prepareFee j f ≤ f.gas by omega)) (Execution.halt stop j)
    next paid =>
      apply run_of_path native (setup.path (show prepareFee j f ≤ f.gas by omega))
      split at h
      next deep =>
        cases h
        have tail := rejectEmpty (p := declined d j f) proxy
          (mem := EVM.put (padded d j f) 0 ([].take d.width)) rfl rfl j
        have cost : (declined d j f).env.gas = budget d j f := by
          change budget d j f - grant d j f + grant d j f = _
          unfold grant; omega
        rw [cost] at tail
        exact refusal proxy (by omega) deep j _ tail
      next depth =>
        cases body : run (ticket d j f).entry (child d j f) with
        | none => rw [body] at h; cases h
        | some out =>
          rw [body] at h
          change (if (Calls.data out.exit).length ≤ d.width then some (Route.delegated out) else none) = some r at h
          split at h
          next small =>
            cases h
            have enter := dispatch proxy
            rw [ite_eq_right (by omega),ite_eq_right depth] at enter
            let p := resume (ticket d j f) out
            have loaded : image p = d.runtime := (resume_image (step_enter enter) body).trans proxy
            apply Execution.Path.enter enter body (Execution.metered body) j
            simp only [Route.result,relay]
            split
            next success =>
              refine acceptResult (p := p) loaded (mem := padded d j f) ?_ small j
              change EVM.Frame.mk 72 [if out.exit.success then 1 else 0] (EVM.put (padded d j f) 0 ((Calls.data out.exit).take d.width)) = _
              rw [ite_eq_left success]
              rfl
            next failure =>
              refine rejectResult (p := p) loaded (mem := padded d j f) ?_ small j
              change EVM.Frame.mk 72 [if out.exit.success then 1 else 0] (EVM.put (padded d j f) 0 ((Calls.data out.exit).take d.width)) = _
              rw [ite_eq_right failure]
              rfl
          next => contradiction

/-- Keep the code test and the storage-owner test distinct. A successful
    child must never overwrite the version flag even if the root discards. -/
def unchanged (j : State) (f : Frame) : Route → Bool
  | .delegated a => a.pending.ledger.state.current f.owner tag == j.ledger.state.current f.owner tag
  | _ => true

def checkImages (d : Config) (addr : Address) (first second : Bytes) (j : State) : Bool :=
  addr != d.first && addr != d.second && d.first != d.second &&
  !Calls.precompile addr && !Calls.precompile d.first && !Calls.precompile d.second &&
  j.ledger.code addr == d.runtime && j.ledger.code d.first == first &&
  j.ledger.code d.second == second

def Admitted (d : Config) (first second : Bytes) (j : State) (f : Frame) : Prop :=
  j.ledger.code d.first = first ∧ j.ledger.code d.second = second ∧
  Calls.precompile d.first = false ∧ Calls.precompile d.second = false ∧
  f.owner ≠ d.first ∧ f.owner ≠ d.second ∧ d.first ≠ d.second ∧
  ¬ Gate.locked j f.owner ∧
  ∃ r, route d j f = some r ∧ unchanged j f r = true

/-- Only the implementation is interpreted. Parent setup, settlement and
    administrative writes reuse the code-specific rules above. -/
def driveProxy (d : Config) (addr : Address) (j : State) :
    List Request → Option (List RecordedCall × State)
  | [] => some ([],j)
  | i :: rest => do
    if ¬i.payable j then none else
      let u := i.credit j
      let f := i.frame
      if !(f.owner == addr && f.codeAt == addr && u.ledger.state.transient addr 0 == 0) then none else
        let r ← route d u f
        if !unchanged u f r then none else
          let o := r.result d u f
          let (qs,k) ← driveProxy d addr (i.settle j o) rest
          return (i.record j o :: qs,k)

def replay (d : Config) (addr : Address) (first second : Bytes)
    (j : State) (xs : List Request) : Option (List RecordedCall × State) :=
  if checkImages d addr first second j && j.ledger.state.current addr tag == 0
    then driveProxy d addr j xs else none

variable {addr : Address} {first second : Bytes} {xs : List Request}
    {qs : List RecordedCall} {k : State}

private theorem soundDrive {s : EVM.Storage.State}
    (code : checkImages d addr first second j = true)
    (base : j.ledger.state.current addr = s.current)
    (played : driveProxy d addr j xs = some (qs,k)) :
    driveJournal j xs = some (qs,k) ∧
    ∃ last, Recorded d.runtime addr (Admitted d first second) s qs last ∧
      k.ledger.state.current addr = last.current := by
  induction xs generalizing j qs s with
  | nil =>
    rw [driveProxy] at played
    cases played
    exact ⟨rfl,s,.nil,base⟩
  | cons i xs ih =>
    rw [driveProxy] at played
    split at played
    · contradiction
    rename_i payable
    dsimp only at played
    split at played
    · contradiction
    rename_i fits
    simp at fits
    obtain ⟨⟨owner,proxy⟩,free⟩ := fits
    cases dispatched : route d (i.credit j) i.frame with
    | none => rw [dispatched] at played; cases played
    | some r =>
      rw [dispatched] at played
      simp only [bind,Option.bind] at played
      split at played
      · contradiction
      rename_i keep
      let o := r.result d (i.credit j) i.frame
      have original := code
      simp only [checkImages,Bool.and_eq_true,Bool.not_eq_true', bne_iff_ne,beq_iff_eq] at code
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨left,right⟩,diff⟩,host⟩,one⟩,two⟩,img⟩,v1⟩,v2⟩ := code
      have installed : Installed d.runtime (i.credit j) i.frame :=
        ⟨proxy.trans owner.symm,by rw [i.images,proxy,img],by rw [proxy,host]⟩
      have ok : Admitted d first second (i.credit j) i.frame := by
        refine ⟨by rw [i.images,v1], by rw [i.images,v2],one,two, by rwa [owner],
          by rwa [owner], diff,?_,r,dispatched,?_⟩
        · simp [Gate.locked,owner,free]
        · simpa using keep
      have actual : run (i.credit j) i.frame = some o := runs installed.image installed.native dispatched
      cases more : driveProxy d addr (i.settle j o) xs with
      | none => rw [more] at played; contradiction
      | some rest =>
        rcases rest with ⟨rs,next⟩
        rw [more] at played
        cases played
        have images : checkImages d addr first second (i.settle j o) = true := by
          unfold checkImages
          rw [Request.installed actual]
          exact original
        have saved : (i.settle j o).ledger.state.current addr = (i.record j o).after.current := by
          rw [i.stored,owner]
        obtain ⟨tail,last,record,endEq⟩ := ih images saved more
        refine ⟨?_,last,.cons owner installed ok ?_ actual record,endEq⟩
        · rw [driveJournal,ite_eq_right payable,actual]
          simp only [bind,Option.bind,tail,pure,Pure.pure]
          rfl
        · simp only [RecordedCall.before,Request.record,project,i.slots,owner,base]

theorem sound (played : replay d addr first second j xs = some (qs,k)) :
    checkImages d addr first second j = true ∧ j.ledger.state.current addr tag = 0 ∧
    driveJournal j xs = some (qs,k) ∧
    ∃ last, Recorded d.runtime addr (Admitted d first second) (project j addr) qs last ∧
      k.ledger.state.current addr = last.current := by
  unfold replay at played
  split at played
  · rename_i ok
    simp only [Bool.and_eq_true,beq_iff_eq] at ok
    exact ⟨ok.1,ok.2,soundDrive ok.1 rfl played⟩
  · contradiction

end FormalEVM.IR.Auto.ProxyJournal
