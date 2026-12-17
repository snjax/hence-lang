import FormalEVM.IR.Auto.TextLayout
import FormalEVM.IR.Auto.GuardedWriter

/-! A source-level check for every successful write, including the return
    of a static subtree with arbitrary warm accesses and returndata. -/
namespace FormalEVM.IR.Auto.Dynamic
open World World.Execution World.Calls
attribute [local irreducible] EVM.read DSL.Bounded.number
set_option maxHeartbeats 900000

abbrev Represents (scope : Type) := scope → EVM.Storage.State → DSL.State → Prop

structure TextSource (scope : Type) where
  program : DSL.Bounded.Program
  action : DSL.Bounded.Action
  valid : DSL.State → Prop
  rep : Represents scope
  target : DSL.State → Nat
  owner : DSL.Signature
  left : Nat
  right : Nat
  key : Nat

def TextSource.Refines {scope : Type} (p : TextSource scope) (l : TextLayout) : Prop :=
  ∀ (live : scope) (s : DSL.State) (st t : EVM.Storage.State) (x y : Bytes)
      (caller : Address), p.valid s → p.rep live st s →
    x.length ≤ p.left → y.length ≤ p.right → l.Changes st t x y →
    ∃ post : DSL.State, p.valid post ∧ p.rep live t post ∧
    p.program.write p.action.method.name [.text x,.text y] {sender := caller.val,read := s}
      [.returned caller.val] ⟨.success 0,[.call (p.target s) p.owner [] .abi .closed
        (.returned caller.val)]⟩ post

def TextSource.Success {scope : Type} (p : TextSource scope) (code : Bytes)
    (accepts : EVM.Input → Prop) : Prop :=
  ∀ (live : scope) (s : DSL.State) (j : State) (f : Frame) (o : Execution.Outcome),
    p.valid s → p.rep live (project j f.owner) s →
    World.Calls.precompile f.codeAt = false → j.ledger.code f.codeAt = code →
    accepts (Pure.input f) → run j f = some o → o.exit.success = true →
    ∃ (a b : Slice) (post : DSL.State),
      Field.get ⟨0,p.left⟩ (f.data.drop 4) = some a ∧
      Field.get ⟨32,p.right⟩ (f.data.drop 4) = some b ∧
      f.readOnly = false ∧ o.exit = .returned [] ∧
      o.pending.ledger.state.logs = j.ledger.state.logs ∧
      p.valid post ∧ p.rep live (project o.pending f.owner) post ∧
      p.program.write p.action.method.name
        [.text (a.bytes (f.data.drop 4)),.text (b.bytes (f.data.drop 4))]
        {sender := f.sender.val,read := s} [.returned f.sender.val]
        ⟨.success 0,[.call (p.target s) p.owner [] .abi .closed (.returned f.sender.val)]⟩ post

theorem Receipt.success {j : State} {q : Process} {ex : Exit} {xs : List Nat}
    {effect : Writer.Effect} {meter : Writer.Meter} {o : Execution.Outcome}
    (receipt : Receipt j q ex xs effect meter (some o)) (ok : o.exit.success = true) :
    q.env.readOnly = false ∧ o.exit = .returned [] ∧
      project o.pending q.env.owner = effect (Pure.input q.env) (context q.journal q.env)
        (project q.journal q.env.owner) xs ∧ agrees q.env.sender ex = true := by
  unfold Receipt at receipt
  split at receipt
  · dsimp only at receipt
    rename_i matched
    have eq := receipt
    split at eq
    · cases eq; contradiction
    next okGas =>
      simp at okGas
      cases eq
      exact ⟨okGas.1,rfl,project_patch ..,by assumption⟩
  · unfold Gate.rejected at receipt
    split at receipt <;> cases receipt <;> contradiction

theorem QueryReceipt.success {j : State} {q : Process} {target : Address} {args : Bytes}
    {xs : List Nat} {effect : Writer.Effect} {meter : Writer.Meter} {o : Execution.Outcome}
    (h : QueryReceipt j q target args xs effect meter (some o)) (ok : o.exit.success = true) :
    ∃ (child : Execution.Outcome), run (StaticRead.entry q target)
      (StaticRead.child q target args) = some child ∧
      agrees q.env.sender child.exit = true ∧ q.env.readOnly = false ∧ o.exit = .returned [] ∧
      let back := StaticRead.finish q target args xs child
      back.journal.ledger = q.journal.ledger ∧
      project o.pending q.env.owner = effect (Pure.input q.env) (context back.journal q.env)
        (project back.journal q.env.owner) xs := by
  unfold QueryReceipt at h
  split at h
  · cases h; contradiction
  split at h
  · unfold Gate.rejected at h
    split at h <;> cases h <;> contradiction
  split at h
  · contradiction
  next child ran =>
    obtain ⟨kept,_,receipt⟩ := h
    obtain ⟨ro,exit,done,valid⟩ := receipt.success ok
    exact ⟨child,ran,valid,ro,exit,kept,done⟩

variable {scope : Type} {p : TextSource scope} {l : TextLayout} {effect : Writer.Effect} {meter : Writer.Meter}
  {code : Bytes} {accepts : EVM.Input → Prop} {start price fee pc dst : Nat} {name : String}

structure TextSource.Bound (p : TextSource scope) (l : TextLayout) : Prop where
  slots : l.apart = true
  params : fields p.action.params = [⟨0,p.left⟩,⟨32,p.right⟩]
  owner : ∀ {s : DSL.State}, p.valid s → p.target s < 2^160
  stored : ∀ {live s st}, p.rep live st s → st.current p.key = p.target s
  same : ∀ {live s st} {t : EVM.Storage.State}, p.rep live st s → t.current = st.current → p.rep live t s
  source : p.Refines l

theorem TextSource.prove (binding : p.Bound l)
    (reader : Installed code accepts start price (fields p.action.params))
    (w : InstalledWrites code accepts p.action name p.owner p.key price fee pc dst effect meter)
    (layout : l.Matches effect p.left p.right) : p.Success code accepts := by
  intro live s j f o valid rep native img accept ran ok
  have parsed := reader j f native img accept
  cases decoded : stack (f.data.drop 4) (fields p.action.params) [] with
  | none =>
    rw [decoded] at parsed
    obtain ⟨k,h⟩ := parsed
    rw [ran] at h
    split at h <;> cases h <;> contradiction
  | some xs =>
    let target : Address := ⟨p.target s,binding.owner valid⟩
    obtain ⟨q,_,ledger,env,_,_,_,_,h⟩ :=
      w.2.2 j f native img accept xs decoded target (binding.stored rep)
    rw [ran] at h
    split at h
    · cases h; contradiction
    obtain ⟨child,_,_,ro,exit,kept,done⟩ := h.success ok
    let back := StaticRead.finish q target (payload p.owner) xs child
    have post : project o.pending f.owner =
        effect (Pure.input f) (context back.journal f) (project back.journal f.owner) xs := by
      unfold back
      rw [env] at done
      exact done
    have fixed : back.journal.ledger = j.ledger := kept.trans ledger
    have current : (project back.journal f.owner).current = (project j f.owner).current := by
      rw [project,project,fixed]
    rw [binding.params] at decoded
    obtain ⟨a,b,fa,fb,stackEq⟩ := pairStack decoded
    have ha := Field.extract fa
    have hb := Field.extract fb
    have ax : (a.bytes (f.data.drop 4)).length ≤ p.left := by rw [ha.size]; exact ha.fits
    have bys : (b.bytes (f.data.drop 4)).length ≤ p.right := by rw [hb.size]; exact hb.fits
    rw [stackEq,layout (Pure.input f) _ _ a b ha hb] at post
    have changes : l.Changes (project back.journal f.owner) (project o.pending f.owner)
        (a.bytes (f.data.drop 4)) (b.bytes (f.data.drop 4)) := by
      rw [post]
      exact TextLayout.changes binding.slots _ _ _ _
    obtain ⟨t,v,r,law⟩ := binding.source live s _ _ _ _ f.sender valid
      (binding.same rep current) ax bys changes
    rw [env] at ro
    refine ⟨a,b,t,fa,fb,ro,exit,?_,v,r,law⟩
    rw [← fixed]
    exact changes.logs

end FormalEVM.IR.Auto.Dynamic
