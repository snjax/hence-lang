import FormalEVM.Market.Payment
import FormalEVM.Exchange.Observation

namespace FormalEVM.Market
open World World.Execution IR
open DSL.Exchange.Full (program)
open IR.ServiceRoute (route)
set_option maxRecDepth 30000
set_option maxHeartbeats 500000

/-- Before any body or attempted guard write, the DSL and the machine
    both reject the request. The frame can exhaust its budget first. -/
structure Denied (j : State) (f : Frame) (target : DSL.Service.Target) (args : List Nat) : Prop where
  routed : route program (Pure.input f) = (target,args)
  failure : ∀ c rs, program.execute target (Exchange.ambient j f) c rs = DSL.Service.reject rs
  receipt : Refusal j f

variable {j : State} {f : Frame} {s : DSL.State} {xs : List Nat} {x : Operation}

theorem Denied.agrees {target : DSL.Service.Target} (h : Denied j f target xs)
    (fit : (Exchange.ambient j f).Valid) (valid : DSL.Exchange.Valid s) (clean : DSL.Ambient.Clean s)
    (rs : List DSL.Service.Answer) (out : DSL.Service.Outcome) (t : DSL.State) :
    program.guardedAdmits false false target (Exchange.ambient j f)
      {sender:=f.sender.val,args:=xs,read:=s,static:=f.readOnly} rs out t ↔
        rs = [] ∧ out = ⟨.failure .empty,[]⟩ ∧ t = s := by
  apply DSL.Service.Program.refused DSL.Exchange.Full.valid fit clean _ _ (h.failure _ _)
  · exact decide_eq_true f.sender.isLt
  · exact (valid.inject fit).pre

structure Allowed (f : Frame) (x : Operation) (xs : List Nat) : Prop where
  hit : x.Hit (Pure.input f)
  named : route program (Pure.input f) = (.named x.endpoint.name,xs)
  value : f.value = 0 ∨ program.payable x.endpoint.name = true

theorem Allowed.decode (h : Allowed f x xs) :
    DSL.Service.decode x.endpoint.types ((f.data.drop 4).map UInt8.toNat) = some xs :=
  (h.hit.named xs).mp h.named

theorem Allowed.base {m : Exchange.Method} (h : Allowed f (.base m) xs) :
    Exchange.Decodes m (Pure.input f) ∧ xs = StaticABI.args (Exchange.method m) (Pure.input f) := by
  have zero : f.value = 0 := by
    rcases h.value with yes | no
    · exact yes
    rw [Operation.payment] at no
    contradiction
  exact (Exchange.Service.Full.decodes (m:=m) (i:=Pure.input f)).mp ⟨zero,h.named⟩

theorem Allowed.liquidity {add : Bool} (h : Allowed f (.liquidity add) xs) :
    Liquidity.size add ≤ f.data.length ∧ xs = Liquidity.args add (Pure.input f) :=
  (Liquidity.decode_iff add _ h.hit.long xs).mp h.decode

theorem Allowed.routed {k : Route.Kind} (h : Allowed f (.routed k) xs) :
    k.Clean (Pure.input f) ∧ xs = (k.order (Pure.input f)).args :=
  (k.decode_iff _ h.hit.long xs).mp h.decode

theorem Allowed.direct {dir : DSL.Exchange.Direction} {e : DSL.Exchange.Exact} {to : Bool}
    (h : Allowed f (.direct dir e to) xs) (d : Snapshot) (eq : d.input = Pure.input f) :
    let k := Direct.Named.arm dir e to
    (k.width ≤ d.input.data.length ∧ k.clean d = true) ∧ xs = (k.order d).args := by
  apply (Direct.Arm.decode_iff d _ (by rw [eq]; exact h.hit.long) xs).mp
  rw [eq]
  exact h.decode

inductive Admission (j : State) (f : Frame) : Prop where
  | locked (busy : Gate.locked j f.owner) (stop : run j f = some (Gate.refusal j f.gas))
  | denied (target : DSL.Service.Target) (xs : List Nat) (h : Denied j f target xs)
  | empty (free : j.ledger.state.transient f.owner 0 = 0) (zero : f.data = [])
      (spec : route program (Pure.input f) = (.empty,[])) (go : run j f = continueAt j f 2198)
  | allowed (free : j.ledger.state.transient f.owner 0 = 0)
      (x : Operation) (xs : List Nat) (valid : Allowed f x xs)

theorem admission (native : Calls.precompile f.codeAt = false)
    (img : j.ledger.code f.codeAt = code) : Admission j f := by
  have miss (free : j.ledger.state.transient f.owner 0 = 0)
      (bad : route program (Pure.input f) = (.invalid,[])) : Admission j f :=
    .denied .invalid [] ⟨bad,fun _ _ => rfl,invalid native img free bad⟩
  cases selection native img with
  | locked busy stop => exact .locked busy stop
  | unknown free _ _ bad _ => exact miss free bad
  | empty free zero spec go => exact .empty free zero spec go
  | selected free x hit _ =>
    cases selected : DSL.Service.decode x.endpoint.types
        (((Pure.input f).data.drop 4).map UInt8.toNat) with
    | none => exact miss free (hit.invalid.mpr selected)
    | some args =>
      have named := (hit.named args).mpr selected
      by_cases pay : f.value = 0 ∨ program.payable x.endpoint.name = true
      · exact .allowed free x args ⟨hit,named,pay⟩
      have sent : f.value ≠ 0 := fun zero => pay (.inl zero)
      have closed := Bool.eq_false_iff.mpr (fun ok => pay (.inr ok))
      exact .denied _ _ ⟨named,fun _ _ => DSL.Service.Program.noValue closed sent,
        nonpayable native img free x hit closed sent⟩

end FormalEVM.Market
