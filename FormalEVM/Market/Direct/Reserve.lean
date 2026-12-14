import FormalEVM.Market.Direct.Read

namespace FormalEVM.Market.Direct
open World World.Execution
open Liquidity (Origin Live)
open DSL.Exchange.Full.Liquidity (ask)
open DSL.Exchange.Full.Trade
set_option maxRecDepth 40000
set_option maxHeartbeats 900000

variable {o : Origin} {p : Process} {d : Snapshot} {k : Arm}

theorem Checks.reserve (h : Live o p o.source) (snap : snapshot p = d)
    (cpu : p.cpu = k.query d)
    (ok : (env d).Valid) (valid : (k.order d).Valid)
    (active : (k.order d).active (env d) = true)
    (silent : k = .receive ↔ d.input.data.length = 0) :
    Checks o p [] (quote (env d) o.source d.caller (k.order d) false) := by
  let token := asset o.source h.valid
  have slot : (project p.journal p.env.owner).current 0 = token.val := h.rep.token
  have self : (env d).self = p.env.owner.val := by rw [←snap]; rfl
  refine Checks.query h (x:=k.top d) (ret:=k.reserve) (xs:=k.rest d) cpu slot
    (Nat.le_trans (k.short d) (by decide)) k.valid ?_ ?_
  · intro ex bad
    simp only [quote,active,↓reduceIte,self]
    unfold PeerCall.result at bad
    cases dec : Wire.decode .uint ex <;> rw [dec] at bad
    · contradiction
    all_goals rfl
  intro q a n after
  obtain ⟨live,same⟩ := stillLive h after
  have pos : q.cpu = ⟨k.reserve,k.stack d,q.cpu.memory⟩ := by
    rw [k.stack_eq d,←after.pc,←after.stack]
  have len := after.size (by rw [cpu]; exact (by decide : ([] : Bytes).length ≤ 64))
  have fit : DSL.Exchange.balanceOf.output.fits n = true := by
    have lt : n < 2^256 := after.mload ▸ EVM.read_lt 32 q.cpu.memory
    exact decide_eq_true lt
  simp only [quote,active,↓reduceIte,ask,fit,self]
  exact Checks.priced live (same.trans snap) pos len after.mload ok valid active silent

theorem Checks.beginTrade {sig : Nat} (img : image p = code)
    (same : p.env.owner = o.pool) (direct : p.env.codeAt = p.env.owner)
    (rw : p.env.readOnly = false) (rep : Exchange.Represents o.scope (Liquidity.localState p) o.source)
    (state : DSL.Exchange.Valid o.source) (snap : snapshot p = d)
    (cpu : p.cpu = ⟨k.pc,[sig],[]⟩) (ok : (env d).Valid)
    (accepted : k.accepted d = true)
    (silent : k = .receive ↔ d.input.data.length = 0) :
    Checks o p [] (quote (env d) o.source d.caller (k.order d) false) := by
  have path := started img snap cpu accepted rw
  have held : Live o (requesting d k p) o.source :=
    ⟨img,same,direct,rw,Gate.acquired (guardStart d k p),rep,state⟩
  simp only [Arm.accepted,Bool.and_eq_true] at accepted
  exact Checks.advance path rfl (Checks.reserve held snap rfl ok
    ((k.clean_iff d).mp accepted.1.2) accepted.2 silent)

end FormalEVM.Market.Direct
