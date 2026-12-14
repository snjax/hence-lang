import Stateful
import FormalEVM.Token.Certified
import FormalEVM.Token.Creation

/-!
Transport from the two independently checked frame certificates to ERC-20
semantics. All conclusions below use EVMLean's reference interpreter. No
premise on `Storage.run` is needed in the final runtime and initcode results.
-/

namespace FormalEVM.Bridge.ERC20
open FormalEVM.EVM
open FormalEVM.Token
open FormalEVM.Bridge.Slots

/-- One schedule for every budget on the same input and pre-state. -/
def Executes (image : Bytes) (i : Input) (e : Storage.Env) (st : Storage.State)
    (schedule : Nat → Storage.Outcome) : Prop :=
  ∀ s, Pure.Entry image s → Pure.input s = i → env s = e → Mirror s st →
    ∀ fuel, gas s < fuel → Matches s st (schedule (gas s)) (reference s fuel)

private theorem liftRun {image i e st schedule} (equiv : Equivalent image)
    (run : ∀ n, Storage.run image i e n st = schedule n) : Executes image i e st schedule := by
  intro s h a b m fuel bound
  rw [←run,←a,←b]
  exact equiv s st h m fuel bound

inductive Receipt (image : Bytes) (keys : Scope) (ty : DSL.Ty) (i : Input) (e : Storage.Env)
    (entry : Storage.State) (s : DSL.State) : DSL.Outcome → DSL.State → Prop where
  | commit {v : Nat} {trace : List DSL.Effect} {next : DSL.State}
      {data : Bytes} {post : Storage.State} {cost need : Nat}
      (encoded : ReturnData ty v data) (logs : Trace e entry trace post.logs)
      (rep : Represents keys post next) (keeps : Preserves i e entry post) (enough : cost ≤ need)
      (check : Executes image i e entry (fun budget => if budget < need then (.exception,entry)
        else (.done false data (budget-cost), post))) :
      Receipt image keys ty i e entry s ⟨.success v,trace⟩ next
  | revert {failure : DSL.Failure} {data : Bytes} {cost need : Nat}
      (wire : ErrorData failure data) (enough : cost ≤ need)
      (check : Executes image i e entry (fun budget => if budget < need then (.exception,entry)
        else (.done true data (budget-cost), entry))) :
      Receipt image keys ty i e entry s ⟨.failure failure,[]⟩ s
  | readonly (static : e.static = true)
      (check : Executes image i e entry (fun _ => (.exception,entry))) :
      Receipt image keys ty i e entry s ⟨.failure .staticViolation,[]⟩ s

private theorem liftReceipt {image keys ty i e st s out next} (equiv : Equivalent image)
    (r : ReceiptFor image keys ty i e st s out next) :
    Receipt image keys ty i e st s out next := by
  cases r with
  | commit encoded logs rep keeps enough run =>
    exact .commit encoded logs rep keeps enough (liftRun equiv run)
  | revert wire enough run => exact .revert wire enough (liftRun equiv run)
  | readonly static run => exact .readonly static (liftRun equiv run)

/-- All nine selectors, ABI errors, malformed inputs and static calls. -/
def Classified (image : Bytes) : Prop :=
  ∀ (keys : Scope) (i : Input) (e : Storage.Env) (st : Storage.State) (s : DSL.State),
    DSL.Examples.Token.Reachable s → e.caller < 2^160 → Represents keys st s →
    (∀ m, Decodes m i → Covers keys i e m) →
    ((∀ m, ¬ Decodes m i) ∧ ∃ cost,
      Executes image i e st (fun budget => ((Bill.mk cost true []).settle budget,st))) ∨
    (∃ m, Decodes m i ∧ (∀ other, Decodes other i → m = other) ∧
      ∃ out next, (∀ a b, Admits m i e s a b ↔ a = out ∧ b = next) ∧
        Receipt image keys (method m).output i e st s out next)

theorem runtime {image : Bytes} (equiv : Equivalent image) (identity : image = Token.code) :
    Classified image := by
  subst image
  intro keys i e st s valid caller rep covers
  rcases Token.certified keys i e st s valid caller rep covers with
    ⟨miss,cost,run⟩ | ⟨m,ok,unique,out,next,spec,r⟩
  · exact .inl ⟨miss,cost,liftRun equiv run⟩
  · exact .inr ⟨m,ok,unique,out,next,spec,liftReceipt equiv r⟩

/-- Fresh state and normal CREATE context. This covers the constructor
    execution only, including deployed bytes. Code deposit is separate. -/
def Initializes (image : Bytes) : Prop :=
  ∀ (i : Input) (sender addr : Nat) (st : Storage.State),
    sender < 2^160 → Creation.Fresh st →
    (i.value ≠ 0 ∧ Executes image i (Creation.env sender addr) st (fun n =>
      if n < 20 then (.exception,st) else (.done true [] (n-20),st))) ∨
    (i.value = 0 ∧ ∃ out next schedule, DSL.Examples.Token.initializes sender [] out next ∧
      (∀ n, Creation.Realizes sender addr n st out next (schedule n)) ∧
      Executes image i (Creation.env sender addr) st schedule)

theorem creation {image : Bytes} (equiv : Equivalent image) (identity : image = Token.init) :
    Initializes image := by
  subst image
  intro i sender addr st caller fresh
  by_cases paid : i.value = 0
  · obtain ⟨out,next,spec,_⟩ := Creation.complete i sender addr st caller fresh paid 0
    exact .inr ⟨paid,out,next,(fun n => Storage.run Token.init i (Creation.env sender addr) n st),
      spec,(fun n => Creation.conforms i sender addr st caller fresh paid n spec),
      liftRun equiv (fun _ => rfl)⟩
  · exact .inl ⟨paid,liftRun equiv (Creation.attached i sender addr st paid)⟩

end FormalEVM.Bridge.ERC20
