import FormalEVM.Stable.Custody
import FormalEVM.Stable.Paid
import FormalEVM.Stable.SeedEntry
import FormalEVM.V1.CommitWorld

namespace FormalEVM.Stable
open World World.Execution World.Calls DSL.Examples.Stable
set_option maxRecDepth 12000

def addr (a : Nat) : Address := Fin.ofNat _ a

theorem listed_val {a : Nat} (h : listed a) : (addr a).val = a := by
  rcases h with rfl|rfl|rfl <;> rfl

theorem listed_other {a : Nat} (h : listed a) : addr a ≠ 257 := by
  rcases h with rfl|rfl|rfl <;> decide

structure System where
  pool : DSL.State
  tokens : Books

abbrev Scopes := Nat → Token.Scope

structure Linked (k : Scopes) (j : State) (z : System) : Prop where
  installed : j.ledger.code 257 = code
  token : ∀ a, listed a → Token.External.Profile (j.ledger.code (addr a))
  pool : StorageRep (project j 257) z.pool
  funds : ∀ a, listed a → Token.Represents (k a) (project j (addr a)) (z.tokens a)
  valid : Custody z.pool z.tokens

structure Footprint (keys : Token.Scope) (sender : Nat) : Prop where
  balances : Token.Move.Layout keys sender 257
  approval : keys (.allowance sender 257)
  separate : Token.Apart keys (.allowance sender 257)

def Tracked (k : Scopes) (sender : Nat) : Prop :=
  ∀ a, listed a → Footprint (k a) sender

structure AtPool (f : Frame) : Prop where
  owner : f.owner = 257
  target : f.codeAt = 257

variable {k : Scopes} {j : State} {f : Frame} {z : System} {p : Process}
  {keys : Token.Scope} {s : DSL.State} {c : V1.Site}

theorem AtPool.native (h : AtPool f) : precompile f.codeAt = false := by
  rw [h.target]; decide

theorem AtPool.fixed (h : AtPool f) : f.owner.val = 257 := by rw [h.owner]; rfl

theorem Linked.rep (h : Linked k j z) (atPool : AtPool f) :
    StorageRep (project j f.owner) z.pool := by rw [atPool.owner]; exact h.pool

theorem Linked.image (h : Linked k j z) (atPool : AtPool f) :
    j.ledger.code f.codeAt = code := by rw [atPool.target]; exact h.installed

theorem Footprint.covers (h : Footprint keys p.env.sender.val)
    (sender : c.packet.sender = p.env.sender) (owner : c.packet.pool = p.env.owner)
    (pool : p.env.owner = 257) (fits : c.packet.amount < EVM.modulus) :
    Token.Covers keys c.packet.input (context p.journal (c.child p)) c.packet.method := by
  have args := c.packet.amount_args fits
  rw [V1.Packet.method] at args ⊢
  rw [V1.Packet.args,sender,owner,pool] at args
  cases kind : c.packet.collect <;> rw [kind] at args
  · change [Token.arg c.packet.input 4, Token.arg c.packet.input 36] =
      [p.env.sender.val,c.packet.amount] at args
    change Token.Move.Layout keys p.env.owner.val (Token.arg c.packet.input 4)
    rw [pool,(List.cons.inj args).1]
    exact ⟨h.balances.dest,h.balances.source,h.balances.credit,h.balances.debit⟩
  · change [Token.arg c.packet.input 4,Token.arg c.packet.input 36,Token.arg c.packet.input 68] =
      [p.env.sender.val,257,c.packet.amount] at args
    obtain ⟨src,rest⟩ := List.cons.inj args
    change Token.Move.Layout keys (Token.arg c.packet.input 4) (Token.arg c.packet.input 36) ∧
      keys (.allowance (Token.arg c.packet.input 4) p.env.owner.val) ∧
      Token.Apart keys (.allowance (Token.arg c.packet.input 4) p.env.owner.val)
    rw [pool,src,(List.cons.inj rest).1]
    exact ⟨h.balances,h.approval,h.separate⟩

theorem Linked.enabled {a : Nat} (h : Linked k p.journal z) (tracked : Tracked k p.env.sender.val)
    (pool : p.env.owner = 257) (li : listed a) (target : c.target = addr a)
    (sender : c.packet.sender = p.env.sender) (owner : c.packet.pool = p.env.owner)
    (fits : c.packet.amount < EVM.modulus) : c.Enabled (k a) (z.tokens a) p := by
  refine ⟨?_,by rw [target]; exact h.token a li,(h.valid.covered a li).asset.reachable,
    by rw [target]; exact h.funds a li,fits,(tracked a li).covers sender owner pool fits⟩
  rw [target]
  rcases li with rfl|rfl|rfl <;> decide

theorem StorageRep.stable {st st' : EVM.Storage.State} (r : StorageRep st s)
    (same : st'.current = st.current) : StorageRep st' s :=
  ⟨fun a ha => by rw [same]; exact r.coin a ha,r.balance,r.fees,
    by rw [same]; exact r.issued,r.shares,r.owner⟩

theorem Linked.rebase {j' : State} (h : Linked k j z)
    (same : j'.ledger = j.ledger) : Linked k j' z := by
  have eq : ∀ who, (project j' who).current = (project j who).current := by
    intro who
    simp only [project,same]
  exact ⟨by rw [same]; exact h.installed,by rw [same]; exact h.token,h.pool.stable (eq 257),
    fun a ha c hc => (congrFun (eq (addr a)) c.slot).trans (h.funds a ha c hc),h.valid⟩

theorem Linked.atSeed (h : Linked k j z) (f : Frame) :
    Linked k (Seed.prepared j f).journal z :=
  h.rebase (congrArg (·.ledger) (patch_project j f.owner))

structure Settled (k : Scopes) (p : Process) (s : DSL.State) (tokens : Books) : Prop where
  atPool : AtPool p.env
  installed : image p = code
  token : ∀ a, listed a → Token.External.Profile (p.journal.ledger.code (addr a))
  pool : StorageRep (project p.journal p.env.owner) s
  funds : ∀ a, listed a → Token.Represents (k a) (project p.journal (addr a)) (tokens a)
  held : p.journal.ledger.state.transient p.env.owner 0 = 1
  mutable : p.env.readOnly = false

variable {tokens : Books} {t : DSL.State} {post : EVM.Storage.State}

theorem Settled.publish (h : Settled k p s tokens)
    (rep : StorageRep post t) (valid : Custody t tokens) :
    Linked k (V1.Commit.publish p post) ⟨t,tokens⟩ := by
  have pool := h.atPool.owner
  have installed := h.installed
  rw [image,h.atPool.target] at installed
  refine ⟨installed,h.token,?_,?_,valid⟩
  · change StorageRep (project (patch p.journal p.env.owner post) 257) t
    rw [pool,project_patch]; exact rep
  · intro a ha c hc
    have diff : addr a ≠ p.env.owner := by rw [pool]; exact listed_other ha
    change (if addr a = p.env.owner then post.current else
      p.journal.ledger.state.current (addr a)) c.slot = _
    rw [ite_eq_right diff]; exact h.funds a ha c hc

theorem free_publish (p : Process) (post : EVM.Storage.State) :
    Free (V1.Commit.publish p post) p.env := by
  simp [Free,V1.Commit.publish,writeTransient]

end FormalEVM.Stable
