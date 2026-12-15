import FormalEVM.IR.Auto.ServiceDispatch
import FormalEVM.IR.Auto.Rollback

/-! Classify failed calls from source alone. Compare both the full EVM
    result and the DSL relation without assuming a successful execution. -/
namespace FormalEVM.IR.Auto.ServiceReplay
open DSL.Service EVM World.Execution

variable {raw : List Nat} {deps : Imports} {code : Bytes} {q : Bucket.Plan}
  {ts : Targets} {receiver : Nat} {hs : List Header} {rs : List Decoder}
  {p : Program} {j : State} {f : World.Frame}

def denied (p : Program) (i : Input) : Prop :=
  match (ServiceRoute.route p i).1 with
  | .invalid => True
  | .empty => False
  | .named name => p.payable name = false ∧ i.value ≠ 0

def refused (j : State) (f : World.Frame) : Prop :=
  ∃ gas, World.Execution.run j f =
    if f.gas < gas then some ⟨j,.exception,0,[]⟩
    else some ⟨j,.reverted [],f.gas - gas,[]⟩

def frameEnv (d : Snapshot) : DSL.Ambient := ⟨d.owner,d.balance,d.time,d.input.value⟩

def frameArgs (d : Snapshot) (static : Bool) (st : DSL.State) (args : List Nat) : DSL.Context :=
  {sender := d.caller, args, read := st, static}

def Rejected (p : Program) (j : State) (f : World.Frame) : Prop :=
  let d := snapshot (start j f)
  let key := ServiceRoute.route p (World.Pure.input f)
  refused j f ∧ ∀ st answers,
    let c := frameArgs d f.readOnly st key.2
    p.execute key.1 (frameEnv d) c answers = DSL.Service.reject answers ∧
    ((frameEnv d).Valid → DSL.Ambient.Clean st → p.base.contract.invariant ((frameEnv d).inject st) →
      ∀ o t, p.admits key.1 (frameEnv d) c answers o t ↔
        answers = [] ∧ o = ⟨.failure .empty,[]⟩ ∧ t = st)

theorem Rejected.of {target : Target} {args : List Nat} (valid : p.valid = true)
    (key : ServiceRoute.route p (World.Pure.input f) = (target,args))
    (evm : refused j f)
    (source : ∀ st answers, let d := snapshot (start j f)
      p.execute target (frameEnv d) (frameArgs d f.readOnly st args) answers =
        DSL.Service.reject answers) : Rejected p j f := by
  unfold Rejected
  rw [key]
  refine ⟨evm,fun st answers => ⟨source st answers,?_⟩⟩
  intro fit clean pre o t
  exact Program.refused (o:=o) (t:=t) valid fit clean
    (c:=frameArgs (snapshot (start j f)) f.readOnly st args)
    (decide_eq_true f.sender.isLt) pre (source st answers)

structure Safety (raw : List Nat) (deps : Imports) (code : Bytes) : Prop where
  rollback : ∀ {j : State} {f : World.Frame} {o}, j.ledger.code f.codeAt = code →
    World.Execution.run j f = some o →
    Rollback.OnFailure j f o ∧ Watched Rollback.OnFailure j (start j f) o
  locked : ∀ {j : State} {f : World.Frame}, j.ledger.code f.codeAt = code →
    World.Calls.precompile f.codeAt = false → Gate.locked j f.owner →
    World.Execution.run j f = some (Gate.refusal j f.gas)
  abi : ∀ {p : Program}, Translation raw deps p → ∀ {j : State} {f : World.Frame},
    j.ledger.code f.codeAt = code → World.Calls.precompile f.codeAt = false →
    denied p (World.Pure.input f) → Rejected p j f

theorem Decoding.safety (a : Decoding raw deps code q ts receiver hs rs) :
    Safety raw deps code := by
  refine ⟨fun _ ran => Rollback.tree ran,fun img native => a.admission.blocked img native,?_⟩
  intro p src j f img native bad
  obtain ⟨_,parsed,valid,_⟩ := a.admission.router.elaborated
  cases Translation.unique src parsed
  have dispatch := a.admission.router.dispatch (roles:=p.endpoints) (describe:=id)
    (by unfold aligned; rw [translated src]; simp) src
  rcases dispatch.2 (World.Pure.input f) with
    invalid | ⟨_,empty,_⟩ | ⟨e,member,args,key,_,hit,_⟩
  · exact Rejected.of valid invalid (a.rejects src img native invalid) (fun _ _ => rfl)
  · simp [denied,empty] at bad
  · change ServiceRoute.route p (World.Pure.input f) = (.named e.name,args) at key
    simp only [denied,key] at bad
    obtain ⟨closed,sent⟩ := bad
    refine Rejected.of valid key ?_ (fun _ _ => Program.noValue closed sent)
    obtain ⟨h,_,ok,path⟩ := a.admission.enter src member (snapshot (start j f)) hit
    have pay := (of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1).2.2.2
    change (snapshot (start j f)).input.value ≠ 0 at sent
    have no : h.accepts (snapshot (start j f)) = false := by
      simp [Header.accepts,pay,closed,sent]
    simp only [no,Bool.false_eq_true,↓reduceIte] at path
    exact (Reach.step path (Reach.done (by decide))).reverted
      (GatedBucket.installed a.admission.router.checked) img native

end FormalEVM.IR.Auto.ServiceReplay
