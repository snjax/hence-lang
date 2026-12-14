import FormalEVM.Proof.OracleRun
import FormalEVM.Proof.WireWords
import FormalEVM.DSL.Forward

namespace FormalEVM.Proof.OracleClient
open World World.Execution LibraryClient
open DSL.Forward
set_option maxRecDepth 9000
set_option maxHeartbeats 700000

def selector (s : Spec) := EVM.methodID s.signature.canonical
def ctx (f : Frame) : DSL.Context :=
  {args := [x (Pure.input f),y (Pure.input f)],sender := f.sender.val,static := f.readOnly}
def decode (e : Exit) := (Wire.decode .uint e).reply

def policy (s : Spec) : Rule State Observation :=
  fun _ f b => s.behavior (x (Pure.input f)) (y (Pure.input f)) (decode b.exit)

def registry (s : Spec) : Registry State Observation where
  assumption _ := policy s
  artifact _ := []
  specification _ _ _ _ := False

variable {j : State} {s : Spec} {a : Address} {f : Frame}

private theorem fits (w : EVM.Bytes) : DSL.Ty.uint.fits (EVM.read 32 w) = true :=
  decide_eq_true (EVM.read_lt 32 _)

private theorem two {x y : Nat} (hx : DSL.Ty.uint.fits x = true)
    (hy : DSL.Ty.uint.fits y = true) (t : DSL.Ty) (n : Nat)
    (h : t = .uint ∧ n = x ∨ t = .uint ∧ n = y) : t.fits n = true := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact hx
  · exact hy

theorem unique (i : EVM.Input) :
    Surface.Single (s.contract a.val) i ↔ accepts (selector s) i := by
  simp [Surface.Single,Surface.Decodes,Surface.Matches,Spec.contract,Spec.forward,
    DSL.Contract.abi,Spec.signature,Surface.args,Surface.words,DSL.Signature.accepts,
    selector,accepts,LibraryABI.allowed,and_assoc]
  intro _ _ _
  exact two (fits (i.data.drop 4)) (fits (i.data.drop 36))

private theorem requestFor (s : Spec) (a : Address) (c : DSL.Context) (ids : Wire.Selectors)
    (u v : Nat) (inputs : c.args = [u,v]) (hx : DSL.Ty.uint.fits u = true)
    (hy : DSL.Ty.uint.fits v = true) :
    Wire.request ids (s.imported a.val) c =
      some ⟨a,EVM.write 4 (ids s.signature.canonical).val ++
        (EVM.write 32 u ++ EVM.write 32 v),.staticCall⟩ := by
  simp [Wire.request,Spec.imported,DSL.Expr.eval,a.isLt,DSL.wireArgs,Spec.signature,
    DSL.Expr.output,hx,hy,inputs,Wire.arguments,Wire.pack]

theorem dispatchFor {ids : Wire.Selectors} (ok : accepts (ids s.signature.canonical).val (Pure.input f)) :
    Wire.frame ids (s.imported a.val) (ctx f) f (remote a j f).child.gas =
      some (remote a j f).child := by
  have words := calldata_words (Pure.input f) ok.1.2
  rw [ok.2] at words
  have hx : DSL.Ty.uint.fits (x (Pure.input f)) = true := fits (f.data.drop 4)
  have hy : DSL.Ty.uint.fits (y (Pure.input f)) = true := fits (f.data.drop 36)
  have request := requestFor s a (ctx f) ids (x (Pure.input f)) (y (Pure.input f)) rfl hx hy
  rw [words] at request
  rw [Wire.frame,request]
  rfl

theorem promise (ok : accepts (selector s) (Pure.input f)) {b : Outcome}
    (remoteRule : summary (registry s) s.dependency (remote a j f).entry (remote a j f).child b) :
    s.behavior (x (Pure.input f)) (y (Pure.input f)) (decode b.exit) := by
  by_cases present : s.promise.isSome = true
  · rw [Spec.dependency,ite_eq_left present] at remoteRule
    change s.behavior (x (LibraryCall.args f.data)) (y (LibraryCall.args f.data)) _ at remoteRule
    have cut : (LibraryCall.args f.data).data = f.data.take 68 := by
      unfold LibraryCall.args
      rw [EVM.sliceTaken (show 0 + 68 ≤ f.data.length from ok.1.2),List.drop_zero]
    unfold x y at remoteRule
    rw [cut,List.drop_take,List.drop_take,readTake (by decide : 32 ≤ 68-4),
      readTake (by decide : 32 ≤ 68-36)] at remoteRule
    exact remoteRule
  · have no := Option.not_isSome_iff_eq_none.mp present
    simp [Spec.behavior,no]

def encode : DSL.Result → Exit
  | .success n => .returned (EVM.write 32 n)
  | .failure _ => .reverted []

theorem exit (s : Spec) (a : Address) (j post : State) (gas : Nat) (e : Exit)
    (seen : List Observation) (x y : Nat) :
    let out := finish j post gas e.success (Calls.data e) seen
    out.exit = .exception ∨ out.exit = encode (s.outcome a.val x y (decode e)).result := by
  cases e with
  | returned bs =>
    by_cases full : 32 ≤ bs.length
    · have ne : bs.isEmpty = false := List.isEmpty_eq_false_iff.mpr (by intro h; simp [h] at full)
      simp [finish,Exit.success,Calls.data,decode,Wire.decode,ne,Nat.not_lt.mpr full,full,
        fits,Wire.Decoded.reply,Spec.outcome,encode,EVM.writeRead full]
      split <;> simp
    · have short := Nat.lt_of_not_ge full
      simp [finish,Exit.success,Calls.data,decode,Wire.decode,full,short,refuse]
      split <;> split <;> simp [Spec.outcome,Wire.Decoded.reply,encode]
  | _ =>
    all_goals simp [finish,Exit.success,Calls.data,decode,Wire.decode,Wire.Decoded.reply,
      Spec.outcome,refuse,encode]
    all_goals split <;> simp


theorem wellFormed (e : Exit) : WellFormed (decode e) := by
  unfold decode
  cases h : (Wire.decode .uint e).reply
  case returned => exact Wire.reply_fits h
  all_goals trivial

/-- Complete classification, with the DSL witness obtained from the same real
    child whose cost, nested calls and journal are used by the machine. -/
structure Refines (s : Spec) (a : Address) (j : State) (f : Frame) (out : Outcome) : Prop where
  decoded : Surface.Single (s.contract a.val) (Pure.input f) ↔ accepts (selector s) (Pure.input f)
  exactRun : model (selector s) a
    (fun st g b => run st g = some b ∧ summary (registry s) s.dependency st g b) j f out
  observation : Requested (selector s) a j f →
    let t := remote a j f
    let u := x (Pure.input f)
    let v := y (Pure.input f)
    Wire.frame Wire.ethereum (s.imported a.val) (ctx f) f t.child.gas = some t.child ∧
      ∃ b, run t.entry t.child = some b ∧ out = afterChild a j f b ∧
        s.behavior u v (decode b.exit) ∧
        (s.contract a.val).admits s.method (ctx f) [decode b.exit]
          (s.outcome a.val u v (decode b.exit)) DSL.empty ∧
        (out.exit = .exception ∨ out.exit = encode (s.outcome a.val u v (decode b.exit)).result)

theorem checked (valid : (s.contract a.val).valid = true)
    (ordinary : Calls.precompile f.codeAt = false)
    (loaded : j.ledger.code f.codeAt = guardedRuntime (selector s) a)
    (supported : Total (scope (selector s) a j f) machine.step)
    (env : Assumptions machine (scope (selector s) a j f) (registry s) s.dependency) :
    ∃ out, run j f = some out ∧ Refines s a j f out := by
  have evidence : Evidence machine (scope (selector s) a j f) (registry s) s.dependency := by
    unfold Spec.dependency
    split <;> exact supported
  obtain ⟨out,ran,h⟩ := execute (sig := selector s) (EVM.methodID_lt s.signature.canonical) ordinary loaded evidence env
  refine ⟨out,ran,unique _,h,?_⟩
  rintro ⟨hit,enough,fee,depth⟩
  rw [model,ite_eq_left hit] at h
  dsimp only at h
  rw [ite_eq_right (not_or.mpr ⟨Nat.not_lt.mpr enough,Nat.not_lt.mpr fee⟩),
      ite_eq_right (Nat.not_lt.mpr depth)] at h
  obtain ⟨b,⟨childRun,rule⟩,_,_,_,eq⟩ := h
  refine ⟨dispatchFor (ids := Wire.ethereum) (s := s) hit,b,childRun,eq,promise hit rule,?_,?_⟩
  · exact (DSL.Forward.admits (c := ctx f) (x := x (Pure.input f)) (y := y (Pure.input f))
      valid (decide_eq_true a.isLt) (decide_eq_true f.sender.isLt) rfl
      (fits (f.data.drop 4)) (fits (f.data.drop 36)) (wellFormed b.exit) _ _).mpr ⟨rfl,rfl⟩
  · rw [eq]
    exact exit s a j _ _ b.exit _ _ _

/-- The requested input includes the trust mode, selector and external address.
    In ABI mode the assumption reduces to True. No remote behavior is derived
    from a bare interface. -/
structure Delivery (raw : List Nat) (a : Address) (init rt : EVM.Bytes)
    (sig base total : Nat) (assumed : Bool) : Prop where
  verified : ∃ s : Spec, (DSL.Forward.parse raw).toOption = some s ∧
    (s.contract a.val).valid = true ∧ s.promise.isSome = assumed ∧ selector s = sig ∧
    rt = guardedRuntime sig a ∧ Deployment.Price (s.contract a.val) init rt base total ∧
    ∀ (j : State) (f : Frame), Calls.precompile f.codeAt = false → j.ledger.code f.codeAt = rt →
      Total (scope sig a j f) machine.step →
      Assumptions machine (scope sig a j f) (registry s) s.dependency →
      ∃ out, run j f = some out ∧ Refines s a j f out

theorem certify {raw : List Nat} {init rt : EVM.Bytes} {sig base total : Nat} {assumed : Bool}
    (source : (DSL.Forward.parse raw).toOption = some s)
    (valid : (s.contract a.val).valid = true) (mode : s.promise.isSome = assumed)
    (id : selector s = sig) (bytes : rt = guardedRuntime sig a)
    (price : Deployment.Price (s.contract a.val) init rt base total) :
    Delivery raw a init rt sig base total assumed := by
  constructor
  refine ⟨s,source,valid,mode,id,bytes,price,?_⟩
  subst sig rt
  intro j f
  exact checked (j := j) (f := f) valid

end FormalEVM.Proof.OracleClient
