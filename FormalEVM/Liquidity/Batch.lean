import FormalEVM.Liquidity.Job
import FormalEVM.Liquidity.Availability

namespace FormalEVM.Liquidity
open World World.Execution DSL.Examples.Liquidity
open FormalEVM.V1 (amount limit dx dy)
open Vault (Child held)
set_option maxRecDepth 12000
set_option maxHeartbeats 380000

variable {k : Scopes} {p q : Process} {j : State} {z : System} {f : Frame}
  {a b : Outcome} {s sa sb : DSL.State} {o : Order}

/-- After successful child calls the pool's old reserves remain in storage
    while the two token models have advanced. This relation is private to
    the locked interval and may not be used to admit a fresh request. -/
structure Settled (k : Scopes) (p : Process) (s a b : DSL.State) : Prop where
  atPool : AtPool p.env
  installed : image p = code
  assetA : p.journal.ledger.code 30 = Token.code
  assetB : p.journal.ledger.code 40 = Token.code
  pool : Represents (project p.journal p.env.owner) s
  left : Token.Represents k.left (project p.journal 30) a
  right : Token.Represents k.right (project p.journal 40) b
  held : p.journal.ledger.state.transient p.env.owner 0 = 1
  mutable : p.env.readOnly = false

theorem Settled.publish {t : DSL.State} {post : EVM.Storage.State} (h : Settled k p s sa sb)
    (rep : Represents post t) (valid : Custody t sa sb) :
    Linked k (V1.Commit.publish p post) ⟨t,sa,sb⟩ := by
  have pool := h.atPool.owner
  have installed := h.installed
  rw [image,h.atPool.target] at installed
  refine ⟨installed,h.assetA,h.assetB,?_,?_,?_,valid⟩
  · change Represents (project (patch p.journal p.env.owner post) 256) t
    rw [pool,project_patch]; exact rep
  · have diff : (30 : Address) ≠ p.env.owner := by rw [pool]; decide
    intro c hc
    change (if (30 : Address) = p.env.owner then post.current else
      p.journal.ledger.state.current 30) c.slot = _
    rw [ite_eq_right diff]; exact h.left c hc
  · have diff : (40 : Address) ≠ p.env.owner := by rw [pool]; decide
    intro c hc
    change (if (40 : Address) = p.env.owner then post.current else
      p.journal.ledger.state.current 40) c.slot = _
    rw [ite_eq_right diff]; exact h.right c hc

theorem free_publish (p : Process) (post : EVM.Storage.State) :
    Free (V1.Commit.publish p post) p.env := by
  simp [Free,V1.Commit.publish,writeTransient]

theorem Linked.settle (h : Linked k p.journal z) (loc : AtPool p.env)
    (kept : o.Kept p q) (rw : p.env.readOnly = false)
    (left : Token.Represents k.left (project q.journal 30) sa)
    (right : Token.Represents k.right (project q.journal 40) sb) :
    Settled k q z.pool sa sb := by
  have owner : q.env.owner = p.env.owner := by rw [kept.env]
  have target : q.env.codeAt = p.env.codeAt := by rw [kept.env]
  refine ⟨⟨owner.trans loc.owner,target.trans loc.target⟩,
    by rw [Execution.image,target,kept.code]; exact h.image loc,
    by rw [kept.code]; exact h.assetA,by rw [kept.code]; exact h.assetB,
    ?_,left,right,by rw [owner]; exact kept.lock,by rw [kept.env]; exact rw⟩
  rw [owner]
  exact (h.rep loc).same (fun i _ => congrFun kept.pool.1 i)

namespace Job
variable {t : Job}

def calls (t : Job) (p : Process) (z : System) (sa sb : DSL.State) :=
  let o := t.order p.env z.pool
  Child 256 (t.front z.left z.right) (Token.method (o.first p).packet.method).name
    (o.first p).packet.args (t.front sa sb) ∧
  Child 256 (t.back z.left z.right) (Token.method (o.second p).packet.method).name
    (o.second p).packet.args (t.back sa sb)

theorem children_iff (loc : AtPool p.env) :
    t.calls p z sa sb ↔ Committed (t.plan p.env z.pool).toOutcome z.left z.right sa sb := by
  have pool := loc.fixed
  cases t with
  | seed =>
    change Child 256 z.left "transferFrom" [p.env.sender.val,p.env.owner.val,amount p.env] sa ∧
      Child 256 z.right "transferFrom" [p.env.sender.val,p.env.owner.val,limit p.env] sb ↔ _
    rw [pool]; rfl
  | provide =>
    change Child 256 z.left "transferFrom"
        [p.env.sender.val,p.env.owner.val,charge (X z.pool) (amount p.env) (S z.pool)] sa ∧
      Child 256 z.right "transferFrom"
        [p.env.sender.val,p.env.owner.val,charge (Y z.pool) (amount p.env) (S z.pool)] sb ↔ _
    rw [pool]; rfl
  | remove => rfl
  | trade d buy =>
    change Child 256 ((trade d buy).front z.left z.right) "transferFrom"
      [p.env.sender.val,p.env.owner.val,dx d buy p.env z.pool] ((trade d buy).front sa sb) ∧
      Child 256 ((trade d buy).back z.left z.right) "transfer"
      [p.env.sender.val,dy d buy p.env z.pool] ((trade d buy).back sa sb) ↔ _
    rw [pool]; cases d <;> rfl

def paid (t : Job) (k : Scopes) (z : System) (p : Process) (a b : Outcome) :=
  (t.order p.env z.pool).Paid (t.front k.left k.right) (t.back k.left k.right)
    (t.front z.left z.right) (t.back z.left z.right) p a b

def finish (t : Job) (z : System) (p : Process) (a b : Outcome) :=
  (t.order p.env z.pool).finish p a b

def children (t : Job) (k : Scopes) (z : System) (p : Process) (a b : Outcome)
    (sa sb : DSL.State) :=
  ∃ ea eb, (t.order p.env z.pool).Children (t.front k.left k.right) (t.back k.left k.right)
    (t.front z.left z.right) (t.back z.left z.right) (t.front sa sb) (t.back sa sb) p a b ea eb

theorem paid.effects (yes : t.paid k z p a b) (loc : AtPool p.env) :
    ∃ sa sb, t.children k z p a b sa sb := by
  obtain ⟨u,v,ea,eb,h⟩ := Order.Paid.children yes loc.fixed
  refine ⟨t.front u v,t.back u v,ea,eb,?_⟩
  cases t with
  | seed | provide | remove => exact h
  | trade d _ => cases d <;> exact h

theorem children.committed (h : t.children k z p a b sa sb) (loc : AtPool p.env) :
    Committed (t.plan p.env z.pool).toOutcome z.left z.right sa sb := by
  obtain ⟨ea,eb,proof⟩ := h
  exact (children_iff (t := t) (z := z) loc).mp ⟨proof.childA,proof.childB⟩

theorem children.settled (proof : t.children k z p a b sa sb) (yes : t.paid k z p a b)
    (h : Linked k p.journal z) (loc : AtPool p.env) :
    Settled k (t.finish z p a b) z.pool sa sb := by
  obtain ⟨ea,eb,child⟩ := proof
  refine h.settle loc (Order.Paid.unchanged yes loc.fixed) (Order.Paid.mutable yes) ?_ ?_
  · cases t with
    | seed | provide | remove => exact child.repA
    | trade d _ => cases d; exact child.repA; exact child.repB
  · cases t with
    | seed | provide | remove => exact child.repB
    | trade d _ => cases d; exact child.repB; exact child.repA

theorem children.custody (proof : t.children k z p a b sa sb)
    (h : Linked k p.journal z) (loc : AtPool p.env) (ok : t.Matches p.env z.pool) :
    let s := t.post p.env z.pool
    Custody s sa sb ∧
      held 256 sa - X s = held 256 z.left - X z.pool ∧
      held 256 sb - Y s = held 256 z.right - Y z.pool := by
  have step := ((success_iff h.valid.pool.valid p.env.sender.isLt).mpr ⟨_,ok,rfl⟩).1
  have committed := proof.committed loc
  exact ⟨h.valid.call step committed,(h.valid.settlement step committed).surplus⟩

/-- The two children required by Order.liveBound follow from the same
    balance and allowance tests as in the mathematical specification. -/
theorem available (h : Linked k p.journal z) (loc : AtPool p.env)
    (ok : t.Matches p.env z.pool) (funds : Funded z.left z.right (t.plan p.env z.pool).trace) :
    ∃ sa sb, t.calls p z sa sb := by
  obtain ⟨sa,sb,paid⟩ := (h.valid.available_iff p.env.sender.isLt ok).mpr funds
  exact ⟨sa,sb,(children_iff (t := t) (z := z) loc).mpr paid⟩

end Job
end FormalEVM.Liquidity
