import FormalEVM.IR.Checked.Wiring

/-! Connect a checked batch to a bounded iteration. The untrusted compiler
    decides which subexpressions to share and in which order to leave them.
    Neither order nor gas annotations are required from the source. -/
namespace FormalEVM.IR.Checked.Prepared
open DSL.Checked (gather)
open EVM IR.Region

structure Plan where
  layout : List Nat
  setup : List Step
  update : List Step

def block (c : Bytes) (pc reject : Nat) (s : DSL.Checked.Prepared) (p : Plan) : Bool :=
  let physical := Wiring.arrange s p.layout
  let ops := p.setup.map Step.op
  let next := Ops.stop reject (pc+1) ops
  decide (s.names.length ≤ 16 ∧ reject ∈ jumpdests c) && label c pc &&
  Wiring.covers s.fixed physical &&
  Cursor.check c reject (pc+1) s.names.length ops &&
  Batch.accepts (Wiring.args s physical) p.setup (inputs s.names.length) &&
  Loop.block c next reject (Wiring.args s physical).length s.limit
    (Wiring.body s physical) p.update s.epsilon

def cost (pc reject : Nat) (s : DSL.Checked.Prepared) (p : Plan) (a : List Nat) :=
  let physical := Wiring.arrange s p.layout
  let ops := p.setup.map Step.op
  let next := Ops.stop reject (pc+1) ops
  1 + (Ops.gas reject ops a + ((gather a (Wiring.args s physical)).map
    (fun xs => Loop.cost next reject s.limit (Wiring.body s physical) p.update xs s.epsilon)).getD 0)

variable {s : DSL.Checked.Prepared} {plan : Plan} {c : Bytes} {i : Input}
  {m : Bytes} {a tail : List Nat} {reject ret pc : Nat}

theorem sound (ok : block c pc reject s plan = true)
    (count : a.length = s.names.length) (words : Words a)
    (target : ret ∈ jumpdests c) (room : tail.length + 25 ≤ 1024) :
    Returned c i m tail reject ret pc a (cost pc reject s plan a) (s.eval a) := by
  simp only [block,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨width,valid⟩,entry⟩,covers⟩,code⟩,shape⟩,body⟩ := ok
  rw [Wiring.project s covers]
  unfold cost
  refine Returned.before (dest:=pc+1) (ys:=a) (paid:=1) ?_ (label.path entry (by simp;omega))
  rw [← count] at code shape
  have run := Batch.path (i:=i) (m:=m) (tail:=ret::tail) valid (by simp;omega) words code shape
  let es := Wiring.args s (Wiring.arrange s plan.layout)
  have e : gather a es = (do let xs ← gather a es; return id xs) := by cases gather a es <;> rfl
  rw [e] at run
  refine Runs.after (stack:=id) (out:=gather a es) run ?_
  intro xs got w
  exact Loop.sound body (Batch.length got) w target room

open World World.Execution

theorem execute {m : EVM.Bytes} {p : Process} (ok : block (image p) pc reject s plan = true)
    (cpu : p.cpu = ⟨pc,a++ret::tail,m⟩) (count : a.length = s.names.length) (words : Words a)
    (deny : Gate.Deny (image p) reject) (target : ret ∈ jumpdests (image p))
    (room : tail.length + 25 ≤ 1024) (j : State) :
    Execution.eval j p = dispatch j p ret tail (cost pc reject s plan a) (s.eval a) :=
  (sound ok count words target room).eval cpu deny j

end FormalEVM.IR.Checked.Prepared
