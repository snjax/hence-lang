import FormalEVM.V1.Job

namespace FormalEVM.V1
open World World.Execution DSL.Examples.V1
set_option maxRecDepth 12000
set_option maxHeartbeats 380000

variable {k : Scopes} {p q : Process} {j : State} {z : System} {f : Frame}
  {a b : Outcome} {s sa sb : DSL.State} {o : Order}

theorem Linked.settle (h : Linked k p.journal z) (loc : AtPool p.env)
    (kept : o.Kept p q) (rw : p.env.readOnly = false)
    (left : Token.Represents k.left (project q.journal 30) sa)
    (right : Token.Represents k.right (project q.journal 40) sb) :
    Settled k q z.pool sa sb := by
  have owner : q.env.owner = p.env.owner := by rw [kept.env]
  have target : q.env.codeAt = p.env.codeAt := by rw [kept.env]
  refine ⟨⟨owner.trans loc.owner,target.trans loc.target⟩,kept.installed (h.image loc),
    by rw [kept.code]; exact h.tokenA,by rw [kept.code]; exact h.tokenB,
    ?_,left,right,by rw [owner]; exact kept.lock,kept.mutable rw⟩
  rw [owner]
  exact (h.rep loc).stable (congrFun kept.pool.1 0) (congrFun kept.pool.1 1) (congrFun kept.pool.1 2)

namespace Job
variable {t : Job}

def calls (t : Job) (p : Process) (z : System) (sa sb : DSL.State) :=
  let o := t.order p.env z.pool
  Child (t.front z.left z.right) (Token.method (o.first p).packet.method).name
    (o.first p).packet.args (t.front sa sb) ∧
  Child (t.back z.left z.right) (Token.method (o.second p).packet.method).name
    (o.second p).packet.args (t.back sa sb)

theorem children_iff (loc : AtPool p.env) :
    t.calls p z sa sb ↔ Committed (t.plan p.env z.pool).toOutcome z.left z.right sa sb := by
  have pool := loc.fixed
  cases t with
  | seed =>
    change Child z.left "transferFrom" [p.env.sender.val,p.env.owner.val,amount p.env] sa ∧
      Child z.right "transferFrom" [p.env.sender.val,p.env.owner.val,limit p.env] sb ↔ _
    rw [pool]; rfl
  | trade d buy =>
    change Child ((trade d buy).front z.left z.right) "transferFrom"
      [p.env.sender.val,p.env.owner.val,dx d buy p.env z.pool] ((trade d buy).front sa sb) ∧
      Child ((trade d buy).back z.left z.right) "transfer"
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
  | seed => exact h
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
    | seed => exact child.repA
    | trade d _ => cases d; exact child.repA; exact child.repB
  · cases t with
    | seed => exact child.repB
    | trade d _ => cases d; exact child.repB; exact child.repA

theorem children.custody (proof : t.children k z p a b sa sb) (yes : t.paid k z p a b)
    (h : Linked k p.journal z) (loc : AtPool p.env) (ok : t.allowed p.env z.pool) :
    let s := t.post p.env z.pool
    Custody s sa sb ∧
      held sa - s (.scalar "reserveA") = held z.left - z.pool (.scalar "reserveA") ∧
      held sb - s (.scalar "reserveB") = held z.right - z.pool (.scalar "reserveB") := by
  have spec := (specification h loc ok (Order.Paid.mutable yes) _ _).mpr ⟨rfl,rfl⟩
  exact h.valid.call spec (proof.committed loc)

end Job
end FormalEVM.V1
