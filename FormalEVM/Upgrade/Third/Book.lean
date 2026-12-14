import FormalEVM.Upgrade.Third.Migration
import FormalEVM.World.Series

namespace FormalEVM.Upgrade.Third
open World World.Calls World.Execution World.Examples.Quota
open Proxy (Addresses)
set_option maxRecDepth 5000

/-- Off-chain replay from the transaction requests and *outer* receipts.
    A delegated upgrade that succeeds but whose forwarding frame fails does
    not change the rights. No storage, implementation code or DSL state is
    consulted by the replay. -/
structure Book where
  upgraded : Bool := false
  reporting : Bool := false
  cap : Nat → Nat := fun _ => 0
  spent : Nat → Nat := fun _ => 0

namespace Book
variable {j : State} {f : Frame} {a : Outcome} {s : DSL.State} {b : Bool} {z : Book}
  {r : Request} {creator : Address}

def recorded (f : Frame) (a : Outcome) (r : Request) : Bool :=
  a.exit.success && decide (EVM.read 4 f.data = r.id)

def after (z : Book) (f : Frame) (a : Outcome) : Book :=
  { upgraded := z.upgraded || recorded f a (.legacy .upgrade)
    reporting := z.reporting || recorded f a .rebase
    cap := fun u =>
      if recorded f a (.legacy .setLimit) ∧ arg (Pure.input f) 0 = u
      then arg (Pure.input f) 1 else z.cap u
    spent := fun u => z.spent u +
      if recorded f a (.legacy .consume) ∧ f.sender.val = u then arg (Pure.input f) 0 else 0 }

def replay (z : Book) (calls : List Invocation) (receipts : List Outcome) : Book :=
  (calls.zip receipts).foldl (fun v pair => v.after pair.1.frame pair.2) z

theorem failed (z : Book) (f : Frame) (no : a.exit.success = false) : z.after f a = z := by
  simp [after,recorded,no]

private theorem recorded_hit (hit : Hits r (Pure.input f)) (ok : a.exit.success = true)
    (q : Request) : recorded f a q = decide (r = q) := by
  have selector : EVM.read 4 f.data = r.id := hit.2.2.1.trans (binding r).symm
  simp only [recorded,ok,selector,Bool.true_and]
  cases r with
  | legacy m =>
    cases m <;> cases q with
    | legacy n => cases n <;> decide +kernel
    | _ => decide +kernel
  | _ =>
    cases q with
    | legacy n => cases n <;> decide +kernel
    | _ => decide +kernel

structure Models (z : Book) (s : DSL.State) (b : Bool) : Prop where
  tag : s version = if z.upgraded then 2 else 1
  active : b = z.reporting
  caps : ∀ u, s (limit u) = z.cap u
  debits : ∀ u, s (used u) = z.spent u

theorem initial (creator : Address) : Models {} (genesis creator) false :=
  ⟨rfl,rfl,fun _ => rfl,fun _ => rfl⟩

theorem Models.commit (h : z.Models s b) (hit : Hits r (Pure.input f))
    (ok : a.exit.success = true) (j : State) :
    (z.after f a).Models (Third.next s (Pure.input f) (Execution.context j f) r)
      (flagAfter b r) := by
  have cfg := recorded_hit hit ok
  cases r with
  | legacy m =>
    cases m <;> constructor <;>
      simp [after,cfg,Third.next,effect,DSL.replace,switched,flagAfter,Execution.context,
        h.tag,h.active,h.caps,h.debits,limit,used,version]
    · intro u
      split <;> simp_all only [Nat.add_zero]
  | _ => constructor <;> simp [after,cfg,Third.next,flagAfter,h.tag,h.active,h.caps,h.debits]

/-- Exact permissions in terms of the replay, including the V1 setup phase. -/
def allows (z : Book) (creator : Address) (f : Frame) : Request → Prop
  | .legacy .setLimit => f.sender = creator ∧ z.upgraded = false ∧
      arg (Pure.input f) 1 ≤ 10^24 ∧ f.readOnly = false
  | .legacy .upgrade => f.sender = creator ∧ z.upgraded = false ∧ f.readOnly = false
  | .legacy .available => True
  | .legacy .consume => z.upgraded = true ∧
      z.spent f.sender.val + arg (Pure.input f) 0 ≤ z.cap f.sender.val ∧ f.readOnly = false
  | .rebase => z.upgraded = true ∧ z.reporting = false ∧ f.sender = creator ∧ f.readOnly = false
  | .report => z.reporting = true

def output (z : Book) (f : Frame) : Request → Bytes
  | .legacy .available => let u := arg (Pure.input f) 0
                          EVM.write 32 (z.cap u - z.spent u)
  | .report => EVM.write 32 (z.spent (arg (Pure.input f) 0) * 1000)
  | _ => []

theorem Models.permits (h : z.Models s b) (valid : Valid creator s b) (j : State)
    (f : Frame) (r : Request) :
    Permitted s b (Pure.input f) (Execution.context j f) r ↔ z.allows creator f r := by
  cases r with
  | legacy m =>
    cases m <;> cases u : z.upgraded <;> simp [allows,Permitted,Allowed,Execution.context,
      h.tag,u,h.caps,h.debits,Fin.ext_iff,(history valid.reach).2.1]
  | _ => cases u : z.upgraded <;> simp [allows,Permitted,Execution.context,h.tag,u,h.active,
      Fin.ext_iff,(history valid.reach).2.1]

theorem Models.answer (h : z.Models s b) (f : Frame) (r : Request) :
    bytes s (Pure.input f) r = z.output f r := by
  cases r with
  | legacy m => cases m <;> simp [bytes,output,payload,Upgrade.answer,h.caps,h.debits]
  | _ => simp [bytes,output,h.debits]

end Book

variable {d : Addresses} {addr creator : Address} {j : State} {f : Frame} {z : Book}
  {a : Outcome} {r : Request}

structure Accounted (d : Addresses) (addr creator : Address) (j : State) (z : Book) : Prop
    extends Proxy.Linked d j addr Third.code where
  originals : ∀ k, k < EVM.modulus → j.ledger.state.original addr k < EVM.modulus
  witness : ∃ s b, Valid creator s b ∧ Represents (project j addr) (encode b s) ∧ z.Models s b

theorem Accounted.opening (h : Accounted d addr creator j z) (o : Opening) :
    Accounted d addr creator (o.enter j) z := by
  obtain ⟨s,b,valid,rep,model⟩ := h.witness
  exact ⟨⟨h.proxy,h.first,h.second,h.native,h.native1,h.native2⟩,rep.valid,
    s,b,valid,preserved (j := j) rfl rep,model⟩

theorem Accounted.ready (h : Accounted d f.owner creator j z) (active : f.codeAt = f.owner) :
    ∃ s b, Ready d j f creator s b ∧ z.Models s b := by
  obtain ⟨s,b,valid,rep,model⟩ := h.witness
  exact ⟨s,b,⟨h.toLinked,active,h.originals,valid,rep⟩,model⟩

theorem Accounted.advance (h : Accounted d f.owner creator j z) (active : f.codeAt = f.owner)
    (trace : Execution.run j f = some a) :
    Accounted d f.owner creator a.pending (z.after f a) := by
  obtain ⟨s,b,ready,model⟩ := h.ready active
  cases ok : a.exit.success with
  | false => rw [ready.rollback trace ok,Book.failed z f ok]; exact h
  | true =>
    have next := ready.next trace
    refine ⟨next.toLinked,next.originals,?_⟩
    obtain ⟨r,_,done,post,_⟩ := ready.applied trace ok
    rw [post,Proxy.stored]
    exact ⟨_,_,done.valid,done.model,model.commit done.hit ok j⟩

/-- Physical state and entitlement of each address at any prefix. The
    reporting phase occupies the high bits of slot 1. Slot 0 selects code. -/
theorem Accounted.storage (h : Accounted d addr creator j z) :
    j.ledger.state.current addr 0 = (if z.upgraded then 2 else 1) ∧
    j.ledger.state.current addr 1 = (if z.reporting then 2^160 + creator.val else creator.val) ∧
    (z.reporting = true → z.upgraded = true) ∧
    ∀ u : Address, j.ledger.state.current addr (2 + 2 * u.val) = z.cap u.val ∧
      j.ledger.state.current addr (3 + 2 * u.val) = z.spent u.val ∧ z.spent u.val ≤ z.cap u.val := by
  obtain ⟨s,b,valid,rep,m⟩ := h.witness
  refine ⟨(rep.atCell .tag).trans ?_,(rep.atCell .administrator).trans ?_,?_,fun u =>
    ⟨(rep.atCell (.ceiling u)).trans ((encode_limit b s _).trans (m.caps _)),
     (rep.atCell (.spent u)).trans ((encode_used b s _).trans (m.debits _)),?_⟩⟩
  · cases b <;> exact m.tag
  · rw [← m.active]
    cases b <;> simp [Cell.key,encode,DSL.replace,(history valid.reach).2.1]
  · intro now
    have two := valid.active (m.active.trans now)
    rw [m.tag] at two
    split at two <;> first | assumption | contradiction
  · rw [← m.debits,← m.caps]
    exact (invariant.mp (history valid.reach).1).2.2.1 _ u.isLt

theorem Accounted.reports (h : Accounted d addr creator j z) (on : z.reporting = true) :
    ∃ t, ReportRep (project j addr) t ∧
      ∀ u : Address, t (remaining u.val) = z.cap u.val - z.spent u.val ∧
        t (reported u.val) = z.spent u.val * 1000 := by
  obtain ⟨s,b,valid,rep,m⟩ := h.witness
  cases m.active.trans on
  refine ⟨remap s,reportRep valid rep,fun u => ?_⟩
  rw [← m.debits,← m.caps]
  exact amounts s u.val

theorem Accounted.rights (h : Accounted d f.owner creator j z) (active : f.codeAt = f.owner)
    (hit : Hits r (Pure.input f)) :
    (∃ need, ∀ gas, (∃ a, Execution.run j {f with gas} = some a ∧ a.exit.success = true) ↔
      z.allows creator f r ∧ j.depth < 1024 ∧ need ≤ gas) ∧
    (∀ a, Execution.run j f = some a → a.exit.success = true →
       a.exit = .returned (z.output f r)) := by
  obtain ⟨s,b,ready,m⟩ := h.ready active
  refine ⟨by simpa only [m.permits ready.valid j f r] using ready.available hit,?_⟩
  intro a trace ok
  obtain ⟨_,_,done,_,ret⟩ := ready.applied trace ok
  rw [Third.unique done.hit hit,m.answer] at ret
  exact ret

end FormalEVM.Upgrade.Third
