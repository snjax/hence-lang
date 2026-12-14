import FormalEVM.World.CallProof
import FormalEVM.World.Boundary
import FormalEVM.EVM.Keccak

namespace FormalEVM.World

def Wire.ethereum : Wire.Selectors :=
  fun signature => ⟨EVM.methodID signature, EVM.methodID_lt signature⟩

namespace Calls

variable {S O : Type} {p : Running S O} {t : Ticket S O} {i : DSL.Interaction}
  {ctx : DSL.Context}

def Ticket.payload (p : Running S O) (t : Ticket S O) : Bytes :=
  EVM.slice (EVM.slice p.cpu.memory 0 (t.msg.memorySize p.cpu.memory))
    t.msg.inOffset t.msg.inSize

/-- Caller compilation obligations at the actual opcode. In particular
    DELEGATECALL cannot implement an ordinary ABI interaction. -/
structure Sent (p : Running S O) (t : Ticket S O) (i : DSL.Interaction) (ctx : DSL.Context) :
    Prop where
  entry : beginCall p = .entered t
  sender : ctx.sender = p.env.sender.val
  static : ctx.static = p.env.readOnly
  encoded : Wire.request Wire.ethereum i ctx =
    some ⟨t.msg.target, t.payload p, t.msg.kind⟩

theorem Sent.frame (h : Sent p t i ctx) :
    Wire.frame Wire.ethereum i ctx p.env t.child.gas = some t.child := by
  have route := (entered h.entry).dispatch
  rw [Wire.frame, h.encoded, frame_gas route]
  exact route

theorem Sent.normal (h : Sent p t i ctx) :
    (t.msg.kind = .call 0 ∨ t.msg.kind = .staticCall) ∧
    t.entry.ledger = p.journal.ledger ∧ t.child.sender = p.env.owner := by
  have enc := h.encoded
  have kind : t.msg.kind = .call 0 ∨ t.msg.kind = .staticCall := by
    unfold Wire.request at enc
    cases targ : i.target.eval ctx with
    | none => simp [targ] at enc
    | some to =>
      by_cases size : to < 2^160
      · cases args : DSL.wireArgs ctx i.method.inputs i.args with
        | none => simp [targ,args] at enc
        | some vs =>
          cases bs : Wire.arguments i.method.inputs vs with
          | none => simp [targ,args,bs] at enc
          | some bytes =>
            simp [targ,size,args,bs] at enc
            rw [← enc.2.2]
            split <;> simp
      · simp [targ,size] at enc
  refine ⟨kind, ?_, (Wire.transport h.frame).2.2.1⟩
  rcases kind with eq | eq <;>
    simp [Ticket.entry, Message.transfer, eq, Ledger.transfer, (entered h.entry).touch, Journal.touch]

/-- The caller sees only the success bit and the full return buffer.
    REVERT, child OOG and pre-entry refusal share the DSL failure reply. -/
def reply (ty : DSL.Ty) (q : Running S O) : DSL.Reply :=
  if q.cpu.stack.headD 0 = 1 then (Wire.decode ty (.returned q.returnData)).reply
  else .reverted

theorem reply_exit (ty : DSL.Ty) (t : Ticket S O) (a : Attempt (Journal S) O) :
    reply ty (finishCall t a) = (Wire.decode ty a.exit).reply := by
  cases a with
  | mk _ exit _ _ => cases exit <;> rfl

/-- The value inserted in the DSL reply list is decoded from the actual
    parent machine after the instruction. The premise on argument setup
    is independent of any behavior of the remote contract. -/
theorem Sent.resume (h : Sent p t i ctx) {body : Bytes → Rule (Journal S) O}
    {out : Result S O} (step : Step body p out) (dsl : DSL.Frame) :
    ∃ q vs bs, out = .next q ∧
      Wire.arguments i.method.inputs vs = some bs ∧
      t.child.data = EVM.write 4 (EVM.methodID i.method.canonical) ++ bs ∧
      let r := reply i.method.output q
      ({dsl with pending := r :: dsl.pending}).interact ctx i =
        some (Wire.resume dsl i t.child.codeAt.val vs r) := by
  simp only [Step,h.entry] at step
  obtain ⟨a,_,rfl⟩ := step
  obtain ⟨vs,bs,layout,data,resume⟩ := Wire.interact h.frame a.exit dsl
  refine ⟨_,vs,bs,rfl,layout,data,?_⟩
  rw [reply_exit]
  exact resume

theorem Sent.journal (h : Sent p t i ctx) (a : Attempt (Journal S) O) :
    (finishCall t a).journal.ledger = (a.finish t.entry).ledger := by
  simp only [finishCall, Attempt.finish]
  split
  · rfl
  · rw [h.normal.2.1, (entered h.entry).touch]; rfl

/-- Lift the three dependency policies through one physical instruction.
    Projection is restricted to ledger state. Every observation by the
    remote party remains visible to the caller proof even on rollback. -/
theorem Sent.protected {X Snap} {p : Running S Phase.Event} {t : Ticket S Phase.Event}
    (h : Sent p t i ctx) (b : Boundary (Ledger S) X Snap)
    {body : Bytes → Rule (Journal S) Phase.Event} {domain : Domain (Journal S)}
    {r : Registry (Journal S) Phase.Event}
    (checked : Evidence (Machine.mk (fun j => j.ledger.code) body) domain r i.dependency)
    (env : Assumptions (Machine.mk (fun j => j.ledger.code) body) domain r i.dependency)
    (active : domain t.entry t.child)
    {valid : X → Prop} (pre : valid (b.state p.journal.ledger))
    (hook : Phase.Preserves (b.config i p.env t.child) valid)
    (bridge : ∀ a, body (t.entry.ledger.code t.child.codeAt) t.entry t.child a →
      Phase.Models (b.config i p.env t.child) (b.state ∘ Journal.ledger) id t.entry t.child a)
    {post : Ledger S → DSL.Reply → Prop}
    (cont : ∀ a, summary r i.dependency t.entry t.child a →
      post (a.finish t.entry).ledger (Wire.decode i.method.output a.exit).reply) :
    (∃ out, Step body p out) ∧
    ∀ out, Step body p out →
      ∃ q seen, out = .next q ∧ post q.journal.ledger (reply i.method.output q) ∧
        valid (b.state q.journal.ledger) ∧ q.observations = p.observations ++ seen ∧
        ∀ e ∈ seen, Phase.Consistent (b.config i p.env t.child) e := by
  obtain ⟨total,cover⟩ := discharge _ _ _ _ checked env
  obtain ⟨a,run⟩ := total _ _ active
  simp only [Step,h.entry]
  refine ⟨⟨_,a,run,rfl⟩,?_⟩
  rintro _ ⟨child,step,rfl⟩
  have initial : valid ((b.state ∘ Journal.ledger) t.entry) := by
    simp only [Function.comp_apply,h.normal.2.1,pre]
  obtain ⟨safe,coherent⟩ := Phase.observed _ hook initial (bridge child step)
  refine ⟨_,child.observed,rfl,?_,?_,?_,coherent⟩
  · rw [reply_exit,h.journal]
    exact cont child (cover _ _ _ active step)
  · rw [h.journal]
    exact safe
  · simp only [finishCall, (entered h.entry).history]

end Calls

end FormalEVM.World
