import FormalEVM.V1.Settlement
import FormalEVM.V1.CommitWorld
import FormalEVM.V1.QuoteEntry
import FormalEVM.V1.SeedEntry
import FormalEVM.V1.ViewWorld

namespace FormalEVM.V1
open World World.Execution World.Calls DSL.Examples.V1
set_option maxRecDepth 12000
set_option maxHeartbeats 600000

/-- Three mathematical states, one journal. The scope describes which
    logical cells are observable in each token's hashed key space. -/
structure System where
  pool : DSL.State
  left : DSL.State
  right : DSL.State

structure Scopes where
  left : Token.Scope
  right : Token.Scope

structure Linked (k : Scopes) (j : State) (z : System) : Prop where
  installed : j.ledger.code 256 = code
  tokenA : j.ledger.code 30 = Token.code
  tokenB : j.ledger.code 40 = Token.code
  pool : StorageRep (project j 256) z.pool
  left : Token.Represents k.left (project j 30) z.left
  right : Token.Represents k.right (project j 40) z.right
  valid : Custody z.pool z.left z.right

structure Footprint (keys : Token.Scope) (sender : Nat) : Prop where
  balances : Token.Move.Layout keys sender 256
  approval : keys (.allowance sender 256)
  separate : Token.Apart keys (.allowance sender 256)

structure Tracked (k : Scopes) (sender : Nat) : Prop where
  left : Footprint k.left sender
  right : Footprint k.right sender

structure AtPool (f : Frame) : Prop where
  owner : f.owner = 256
  target : f.codeAt = 256

variable {k : Scopes} {j : State} {f : Frame} {z : System} {p : Process}
  {keys : Token.Scope} {s : DSL.State} {c : Site}

theorem AtPool.native (h : AtPool f) : precompile f.codeAt = false := by
  rw [h.target]; decide

theorem AtPool.fixed (h : AtPool f) : f.owner.val = 256 := by rw [h.owner]; rfl

theorem Linked.rep (h : Linked k j z) (atPool : AtPool f) :
    StorageRep (project j f.owner) z.pool := by rw [atPool.owner]; exact h.pool

theorem Linked.image (h : Linked k j z) (atPool : AtPool f) :
    j.ledger.code f.codeAt = code := by rw [atPool.target]; exact h.installed

theorem Linked.reserves (h : Linked k j z) (atPool : AtPool f) (d : Direction) :
    j.ledger.state.current f.owner 0 = Quote.reserves d (z.pool d.input) (z.pool d.output) := by
  cases d <;> exact (h.rep atPool).reserves

theorem Linked.bounds (h : Linked k j z) (d : Direction) :
    z.pool d.input ≤ 10^24 ∧ z.pool d.output ≤ 10^24 := by
  obtain ⟨a,b,_⟩ := h.valid.bounds
  cases d
  · exact ⟨a,b⟩
  · exact ⟨b,a⟩

theorem Footprint.covers (h : Footprint keys p.env.sender.val)
    (sender : c.packet.sender = p.env.sender) (owner : c.packet.pool = p.env.owner)
    (pool : p.env.owner = 256) (fits : c.packet.amount < EVM.modulus) :
    Token.Covers keys c.packet.input (context p.journal (c.child p)) c.packet.method := by
  have args := c.packet.amount_args fits
  rw [Packet.method] at args ⊢
  rw [Packet.args,sender,owner,pool] at args
  cases kind : c.packet.collect <;> rw [kind] at args
  · change [Token.arg c.packet.input 4, Token.arg c.packet.input 36] =
      [p.env.sender.val,c.packet.amount] at args
    change Token.Move.Layout keys p.env.owner.val (Token.arg c.packet.input 4)
    rw [pool,(List.cons.inj args).1]
    exact ⟨h.balances.dest,h.balances.source,h.balances.credit,h.balances.debit⟩
  · change [Token.arg c.packet.input 4,Token.arg c.packet.input 36,Token.arg c.packet.input 68] =
      [p.env.sender.val,256,c.packet.amount] at args
    obtain ⟨src,rest⟩ := List.cons.inj args
    change Token.Move.Layout keys (Token.arg c.packet.input 4) (Token.arg c.packet.input 36) ∧
      keys (.allowance (Token.arg c.packet.input 4) p.env.owner.val) ∧
      Token.Apart keys (.allowance (Token.arg c.packet.input 4) p.env.owner.val)
    rw [pool,src,(List.cons.inj rest).1]
    exact ⟨h.balances,h.approval,h.separate⟩

theorem Linked.first (h : Linked k p.journal z) (tracked : Tracked k p.env.sender.val)
    (pool : p.env.owner = 256) (target : c.target = 30)
    (sender : c.packet.sender = p.env.sender) (owner : c.packet.pool = p.env.owner)
    (fits : c.packet.amount < EVM.modulus) : c.Enabled k.left z.left p := by
  refine ⟨by rw [target]; decide,by rw [target,h.tokenA]; exact Token.External.standard,h.valid.left.reachable,
    by rw [target]; exact h.left,fits,tracked.left.covers sender owner pool fits⟩

theorem Linked.second (h : Linked k p.journal z) (tracked : Tracked k p.env.sender.val)
    (pool : p.env.owner = 256) (target : c.target = 40)
    (sender : c.packet.sender = p.env.sender) (owner : c.packet.pool = p.env.owner)
    (fits : c.packet.amount < EVM.modulus) : c.Enabled k.right z.right p := by
  refine ⟨by rw [target]; decide,by rw [target,h.tokenB]; exact Token.External.standard,h.valid.right.reachable,
    by rw [target]; exact h.right,fits,tracked.right.covers sender owner pool fits⟩

theorem Linked.rebase {j' : State} (h : Linked k j z)
    (same : j'.ledger = j.ledger) : Linked k j' z := by
  have eq : ∀ who, (project j' who).current = (project j who).current := by
    intro who
    simp only [project,same]
  refine ⟨by rw [same]; exact h.installed,by rw [same]; exact h.tokenA,
    by rw [same]; exact h.tokenB, h.pool.stable (congrFun (eq 256) 0)
    (congrFun (eq 256) 1) (congrFun (eq 256) 2),?_,?_,h.valid⟩
  · exact fun c hc => (congrFun (eq 30) c.slot).trans (h.left c hc)
  · exact fun c hc => (congrFun (eq 40) c.slot).trans (h.right c hc)

theorem Linked.atSeed (h : Linked k j z) (f : Frame) :
    Linked k (Seed.prepared j f).journal z :=
  h.rebase (congrArg (·.ledger) (patch_project j f.owner))

theorem Linked.atPrice (h : Linked k j z) (f : Frame) (d : Direction) (buy : Bool) (x y : Nat) :
    Linked k (Quote.priced j f d buy x y).journal z :=
  h.rebase (congrArg (·.ledger) (patch_project j f.owner))

/-- After successful child calls the pool's old reserves remain in storage
    while the two token models have advanced. This relation is private to
    the locked interval and may not be used to admit a fresh request. -/
structure Settled (k : Scopes) (p : Process) (s a b : DSL.State) : Prop where
  atPool : AtPool p.env
  installed : image p = code
  tokenA : p.journal.ledger.code 30 = Token.code
  tokenB : p.journal.ledger.code 40 = Token.code
  pool : StorageRep (project p.journal p.env.owner) s
  left : Token.Represents k.left (project p.journal 30) a
  right : Token.Represents k.right (project p.journal 40) b
  held : p.journal.ledger.state.transient p.env.owner 0 = 1
  mutable : p.env.readOnly = false

variable {a b t : DSL.State} {post : EVM.Storage.State}

theorem Settled.publish (h : Settled k p s a b)
    (rep : StorageRep post t) (valid : Custody t a b) :
    Linked k (Commit.publish p post) ⟨t,a,b⟩ := by
  have pool := h.atPool.owner
  have installed := h.installed
  rw [image,h.atPool.target] at installed
  refine ⟨installed,h.tokenA,h.tokenB,?_,?_,?_,valid⟩
  · change StorageRep (project (patch p.journal p.env.owner post) 256) t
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
    Free (Commit.publish p post) p.env := by
  simp [Free,Commit.publish,writeTransient]

end FormalEVM.V1
