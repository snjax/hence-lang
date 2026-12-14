import FormalEVM.Liquidity.System
import FormalEVM.Liquidity.Settlement
import FormalEVM.Liquidity.QuoteEntry
import FormalEVM.Liquidity.SeedEntry

namespace FormalEVM.Liquidity
open World World.Execution World.Calls DSL.Examples.V1
set_option maxRecDepth 12000
set_option maxHeartbeats 600000

variable {k : Scopes} {j : State} {f : Frame} {z : System} {p : Process}
  {keys : Token.Scope} {s : DSL.State} {c : Site}

theorem Footprint.covers (h : Footprint keys p.env.sender.val)
    (sender : c.packet.sender = p.env.sender) (owner : c.packet.pool = p.env.owner)
    (pool : p.env.owner = 256) (fits : c.packet.amount < EVM.modulus) :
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
  refine ⟨by rw [target]; decide,by rw [target,h.assetA]; exact Token.External.standard,h.valid.left.reachable,
    by rw [target]; exact h.left,fits,tracked.left.covers sender owner pool fits⟩

theorem Linked.second (h : Linked k p.journal z) (tracked : Tracked k p.env.sender.val)
    (pool : p.env.owner = 256) (target : c.target = 40)
    (sender : c.packet.sender = p.env.sender) (owner : c.packet.pool = p.env.owner)
    (fits : c.packet.amount < EVM.modulus) : c.Enabled k.right z.right p := by
  refine ⟨by rw [target]; decide,by rw [target,h.assetB]; exact Token.External.standard,h.valid.right.reachable,
    by rw [target]; exact h.right,fits,tracked.right.covers sender owner pool fits⟩

theorem Linked.rebase {j' : State} (h : Linked k j z)
    (same : j'.ledger = j.ledger) : Linked k j' z := by
  have eq : ∀ who, (project j' who).current = (project j who).current := by
    intro who
    simp only [project,same]
  refine ⟨by rw [same]; exact h.installed,by rw [same]; exact h.assetA,
    by rw [same]; exact h.assetB, h.pool.same (fun i _ => congrFun (eq 256) i),?_,?_,h.valid⟩
  · exact fun c hc => (congrFun (eq 30) c.slot).trans (h.left c hc)
  · exact fun c hc => (congrFun (eq 40) c.slot).trans (h.right c hc)

theorem Linked.atSeed (h : Linked k j z) (f : Frame) :
    Linked k (Seed.prepared j f).journal z :=
  h.rebase (congrArg (·.ledger) (patch_project j f.owner))

theorem Linked.atPrice (h : Linked k j z) (f : Frame) (d : Direction) (buy : Bool) (x y : Nat) :
    Linked k (Quote.priced j f d buy x y).journal z :=
  h.rebase (congrArg (·.ledger) (patch_project j f.owner))

end FormalEVM.Liquidity
