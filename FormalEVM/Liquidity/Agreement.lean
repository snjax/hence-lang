import FormalEVM.Liquidity.Matching
import FormalEVM.Liquidity.Link

namespace FormalEVM.Liquidity.Job
open World World.Execution DSL.Examples.Liquidity
open DSL.Examples.V1 (Direction replies)
open FormalEVM.V1 (amount limit amount_lt limit_lt dx dy sizes)
set_option maxRecDepth 6000
set_option maxHeartbeats 360000

variable {t : Job} {f : Frame} {s : DSL.State} {j : State} {k : Scopes} {z : System}
  {p : Process}

theorem payoutFits (bound : Bounds s) (ok : Change.Allowed .remove f s) :
    payout (X s) (amount f) (S s) < 2^256 ∧ payout (Y s) (amount f) (S s) < 2^256 := by
  have cap : amount f ≤ S s := Nat.le_trans ok.2.1 (bound.valid.limit _)
  have large : 10^24 < 2^256 := by decide
  exact ⟨Nat.lt_of_le_of_lt (payout_le cap _) (Nat.lt_of_le_of_lt bound.a large),
    Nat.lt_of_le_of_lt (payout_le cap _) (Nat.lt_of_le_of_lt bound.b large)⟩

theorem agrees (bound : Bounds s) (owner : f.owner.val = 256) (ok : t.allowed f s) : t.Matches f s := by
  have word : arg (Pure.input f) 68 < 2^256 := EVM.read_lt 32 _
  cases t with
  | seed =>
    change Seed.Allowed f s at ok
    exact Success.seed (s := s) (lp := f.sender.val) (amount_lt f) (limit_lt f)
      ok.1 ok.2.1 ok.2.2.1 ok.2.2.2.1 ok.2.2.2.2
  | provide =>
    change Change.Allowed .provide f s at ok
    obtain ⟨active,pos,cap,user,other,a,b⟩ := ok
    exact Success.provide (s := s) (lp := f.sender.val) (amount_lt f) (limit_lt f)
      word active pos cap user other a b
  | remove =>
    change Change.Allowed .remove f s at ok
    have pay := payoutFits bound ok
    obtain ⟨pos,cap,user,other,a,b,nonzero⟩ := ok
    exact Success.remove (s := s) (lp := f.sender.val) (amount_lt f) (limit_lt f)
      word pos cap user other a b nonzero pay.1 pay.2
  | trade d buy => exact trade_matches d buy bound owner ok

theorem specification (h : Linked k j z) (loc : AtPool f)
    (ok : t.allowed f z.pool) (rw : f.readOnly = false) :
    ∀ out next, Admits t.api f z.pool replies out next ↔
      out = (t.plan f z.pool).toOutcome ∧ next = t.post f z.pool :=
  (agrees h.bounds loc.fixed ok).specification h.bounds.valid rw

theorem enabled (h : Linked k p.journal z) (loc : AtPool p.env)
    (scope : Tracked k p.env.sender.val) (ok : t.allowed p.env z.pool) :
    let o := t.order p.env z.pool
    (o.first p).Enabled (t.front k.left k.right) (t.front z.left z.right) p ∧
    (o.second p).Enabled (t.back k.left k.right) (t.back z.left z.right) p := by
  cases t with
  | seed =>
    exact ⟨h.first scope loc.owner rfl rfl rfl (amount_lt p.env),
      h.second scope loc.owner rfl rfl rfl (limit_lt p.env)⟩
  | provide =>
    change Change.Allowed .provide p.env z.pool at ok
    have left := Nat.lt_of_le_of_lt ok.2.2.2.2.2.1 (limit_lt p.env)
    have right := Nat.lt_of_le_of_lt ok.2.2.2.2.2.2 (show arg (Pure.input p.env) 68 < 2^256 from EVM.read_lt 32 _)
    exact ⟨h.first scope loc.owner rfl rfl rfl left, h.second scope loc.owner rfl rfl rfl right⟩
  | remove =>
    have pay := payoutFits (f := p.env) h.bounds ok
    exact ⟨h.first scope loc.owner rfl rfl rfl pay.1,h.second scope loc.owner rfl rfl rfl pay.2⟩
  | trade d buy =>
    obtain ⟨sx,sy,_⟩ := sizes p.env d buy z.pool (h.bounds.reserves d).2 ok
    cases d
    · exact ⟨h.first scope loc.owner rfl rfl rfl sx,h.second scope loc.owner rfl rfl rfl sy⟩
    · exact ⟨h.second scope loc.owner rfl rfl rfl sx,h.first scope loc.owner rfl rfl rfl sy⟩

end FormalEVM.Liquidity.Job
