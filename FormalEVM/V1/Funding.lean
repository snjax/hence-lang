import FormalEVM.Token.MoveBound
import FormalEVM.V1.Kept
import FormalEVM.V1.Custody

namespace FormalEVM.V1.Site
open World World.Execution World.Calls
set_option maxRecDepth 12000
set_option maxHeartbeats 550000

variable {c : Site} {k : Token.Scope} {s t : DSL.State} {p q : Process}
variable {cost need : Nat} {post : EVM.Storage.State}

/-- A successful DSL call determines a gas-independent local post-state.
    The threshold allows a guard higher than the consumed gas. -/
structure Budget (c : Site) (p : Process) (cost need : Nat) (post : EVM.Storage.State) : Prop where
  le : cost ≤ need
  limit : need ≤ Token.MaxGas.reserve
  run : ∀ gas, need ≤ gas → EVM.Storage.run (p.journal.ledger.code c.target) c.packet.input
    (context p.journal (c.child p)) gas (project p.journal c.target) =
      (.done false (EVM.write 32 1) (gas-cost),post)

theorem Enabled.complete (h : c.Enabled k s p) (nonzero : p.env.owner.val ≠ 0)
    (mutable : p.env.readOnly = false) :
    Token.External.Complete (p.journal.ledger.code c.target) c.packet.input (context p.journal (c.child p))
      (project p.journal c.target) := by
  let e := context p.journal (c.child p)
  have caller : e.caller ≠ 0 := nonzero
  have decoded := c.packet.decodes h.fits
  have keys := h.covers
  rw [Packet.method] at decoded keys
  split at decoded
  next yes =>
    rw [ite_eq_left yes] at keys
    have member : k (.allowance (Token.arg c.packet.input 4) e.caller) := keys.2.1
    have eq := h.rep _ member
    simp only [Token.Cell.Matches,Token.Cell.key,Token.Cell.slot] at eq
    apply h.installed.transferFrom decoded _ caller mutable
    rw [eq]
    exact (h.valid.valid.2 _ _).1
  next => exact h.installed.transfer decoded _ caller mutable

theorem Enabled.budgetAt (h : c.Enabled k s p) {addr : Nat}
    (pool : p.env.owner.val = addr) (nonzero : addr ≠ 0)
    (mutable : p.env.readOnly = false)
    (child : ∃ events, DSL.Examples.Token.admits (Token.method c.packet.method).name
      {args := c.packet.args, sender := addr, read := s} [] {result := .success 1,trace := events} t) :
    ∃ cost need post, c.Budget p cost need post := by
  obtain ⟨events,spec⟩ := child
  have actual : Token.Admits c.packet.method c.packet.input (context p.journal (c.child p)) s
      ⟨.success 1,events⟩ t := by
    have caller : (context p.journal (c.child p)).caller = addr := pool
    have mode : (context p.journal (c.child p)).static = false := mutable
    rw [Token.Admits,c.packet.amount_args h.fits,caller,mode]
    exact spec
  have output : (Token.method c.packet.method).output = .bool := by
    unfold Packet.method
    split <;> rfl
  obtain ⟨out,next,unique,receipt⟩ := h.installed.methodCorrect c.packet.method (c.packet.decodes h.fits)
    h.valid (e := context p.journal (c.child p)) p.env.owner.isLt h.rep h.covers output
  obtain ⟨rfl,rfl⟩ := (unique _ _).mp actual
  rw [output] at receipt
  cases receipt with
  | @commit _ _ _ _ post cost need encoded _ _ _ le run =>
    cases encoded
    have limit : need ≤ Token.MaxGas.reserve := by
      apply Nat.le_of_not_gt
      intro low
      have completed := h.complete (pool.symm ▸ nonzero) mutable
      unfold Token.External.Complete at completed
      rw [run,ite_eq_left low] at completed
      exact completed rfl
    refine ⟨cost,need,post,le,limit,?_⟩
    intro gas enough
    rw [run,ite_eq_right (Nat.not_lt_of_ge enough)]

theorem Enabled.budget (h : c.Enabled k s p) (pool : p.env.owner.val = 256)
    (mutable : p.env.readOnly = false)
    (child : Child s (Token.method c.packet.method).name c.packet.args t) :
    ∃ cost need post, c.Budget p cost need post :=
  h.budgetAt pool (by decide) mutable child

theorem Budget.move (h : c.Budget p cost need post) (j : q.journal = p.journal)
    (owner : q.env.owner = p.env.owner) (mode : q.env.readOnly = p.env.readOnly) :
    c.Budget q cost need post := by
  refine ⟨h.le,h.limit,fun gas enough => ?_⟩
  have same : context q.journal (c.child q) = context p.journal (c.child p) := by
    simp only [context,child,j,owner,mode]
  rw [same,j]
  exact h.run gas enough

/-- EIP-150 retains floor(budget / 64) in the parent. The second term
    guarantees that 41 gas remain to check the ABI response. -/
def minimum (fee cost need : Nat) := fee + max (need + need / 63) (cost + 41)

def settled (c : Site) (j : State) (post : EVM.Storage.State) : State :=
  patch (j.touch c.target) c.target post

theorem funded (h : c.Enabled k s p) (pos : Position c.pc) (small : c.rest.length ≤ 6)
    (installed : image p = code) (room : p.journal.depth+1 ≤ 1024)
    (receipt : c.Budget p cost need post) (enough : minimum (c.fee p) cost need ≤ p.env.gas) :
    ∃ a, c.Result k s p a ∧ a.exit.success = true ∧ Path (c.atCall p) (c.after p a) ∧
      (c.after p a).env.gas = p.env.gas - (c.fee p + cost + 41) ∧
      (c.after p a).journal = c.settled p.journal post := by
  have op : opcode (c.atCall p) = 0xf1 := by
    change ((image p)[c.pc]?.getD 0).toNat = 0xf1
    rw [installed]; exact pos.callOp
  unfold minimum at enough
  have affordable : need ≤ c.offer p := by
    rw [c.forwarded_exact p]
    unfold budget
    omega
  obtain ⟨a,info,path⟩ := executed op (by omega) room h
  have physical := info.summary.physical
  rw [c.entry,localRun] at physical
  change observe _ c.target
    (EVM.Storage.run (p.journal.ledger.code c.target) c.packet.input (context p.journal (c.child p))
      (c.offer p) (project p.journal c.target)) = some a at physical
  rw [receipt.run _ affordable] at physical
  have actual := Option.some.inj physical
  have yes : a.exit.success = true := by rw [←actual]; rfl
  have left : a.gasLeft = c.offer p - cost := by rw [←actual]
  have resumed := info.resumeGas
  rw [left] at resumed
  have gas : (resume (c.ticket p) a).env.gas = p.env.gas - (c.fee p + cost) := by
    have le := receipt.le
    rw [resumed]
    unfold budget
    omega
  have check := info.checked installed pos small
  simp only [yes,↓reduceIte] at check
  refine ⟨a,info,yes,path.trans (check.path (by omega)),?_,?_⟩
  · change (resume (c.ticket p) a).env.gas - 41 = _
    rw [gas,Nat.sub_sub]
  · rw [c.committed p yes,←actual]
    rfl

theorem Enabled.move (h : c.Enabled k s p) (j : q.journal = p.journal)
    (owner : q.env.owner = p.env.owner) (mode : q.env.readOnly = p.env.readOnly) :
    c.Enabled k s q := by
  refine ⟨h.native,?_,h.valid,?_,h.fits,?_⟩
  · rw [j]; exact h.installed
  · rw [j]; exact h.rep
  · have same : context q.journal (c.child q) = context p.journal (c.child p) := by
      simp only [context,child,j,owner,mode]
    rw [same]; exact h.covers

theorem Enabled.sibling {d : Site} (h : c.Enabled k s p) (other : c.target ≠ d.target)
    (post : EVM.Storage.State) : c.Enabled k s {p with journal := d.settled p.journal post} := by
  refine ⟨h.native,h.installed,h.valid,?_,h.fits,h.covers⟩
  intro cell member
  have current : (d.settled p.journal post).ledger.state.current c.target =
      p.journal.ledger.state.current c.target := by
    simp [settled,patch,other,Journal.touch]
  exact (congrFun current cell.slot).trans (h.rep cell member)

end FormalEVM.V1.Site
