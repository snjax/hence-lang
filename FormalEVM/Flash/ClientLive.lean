import FormalEVM.Flash.ClientPayLive

namespace FormalEVM.Flash.Client
open World World.Execution World.Calls
variable [ClientSite]
set_option maxRecDepth 12500
set_option maxHeartbeats 680000

variable {k : Token.Scope} {s t u : DSL.State} {z n b : Nat}
  {j : State} {f : Frame}

def reserve := 88000

/-- If both repayments are enabled by the token DSL, a sufficiently funded
    borrower completes the denied read and both repayment calls. The bound
    on total consumption is independent of the initial warm set. -/
theorem live (h : Ready k s z (start j f)) (layout : Layout k)
    (native : precompile f.codeAt = false) (sender : Authorized f)
    (principal : arg (Pure.input f) 4 = n) (premium : arg (Pure.input f) 36 = b)
    (firstPay : V1.Child s "transferFrom" [borrowerId,256,n] t)
    (secondPay : V1.Child t "transferFrom" [borrowerId,256,b] u)
    (room : j.depth+2 ≤ 1024) (funded : reserve ≤ f.gas) :
    ∃ r, run j f = some r ∧ Trace k s u z j f n b r ∧ f.gas ≤ r.gasLeft + reserve := by
  unfold reserve at funded ⊢
  have word : n < EVM.modulus := principal ▸ EVM.read_lt 32 _
  have fits : b < EVM.modulus := premium ▸ EVM.read_lt 32 _
  have entry := (beginRead h.program sender).path (by change 94 ≤ f.gas; omega)
  have initial : Ready k s z (startProbe j f) := (h.advance _ _).advance _ _
  obtain ⟨p,probeDone,left⟩ := probeLive initial (by change j.depth+1 ≤ 1024; omega)
    (by change 3000 ≤ f.gas - 57 - 37; omega)
  change f.gas - 57 - 37 ≤ p.env.gas + 2791 at left
  have space : p.journal.depth+2 ≤ 1024 := by rw [probeDone.journal]; exact room
  have path₁ := entry.trans probeDone.path
  have amount : arg (Pure.input p.env) 4 = n := by
    unfold arg
    rw [show (Pure.input p.env).data = _ from probeDone.payload]
    exact principal
  have a := (first probeDone.ready.program probeDone.cpu amount).path (by omega)
  let one := Route.principal n
  have ready₁ : Ready k s z (prepare one p) := probeDone.ready.advance _ _
  obtain ⟨q,paid₁,left₁,depth⟩ := payLive (c := one) ready₁ layout rfl word space firstPay
    (by change 43000 ≤ p.env.gas - 37; omega)
  change p.env.gas - 37 ≤ q.env.gas + 41616 at left₁
  change q.journal.depth = p.journal.depth at depth
  have seen := probeDone.seen paid₁.depth
  have path₂ := (path₁.trans a).trans paid₁.path
  have fee : arg (Pure.input q.env) 36 = b := by
    have data : q.env.data = f.data := paid₁.payload.trans probeDone.payload
    unfold arg
    rw [show (Pure.input q.env).data = _ from data]
    exact premium
  have d := (second (n := n) paid₁.ready paid₁.cpu fee).path (by omega)
  let two := Route.premium b
  have ready₂ : Ready k t z (prepare two q) := paid₁.ready.advance _ _
  obtain ⟨v,paid₂,left₂,_⟩ := payLive (c := two) ready₂ layout rfl fits
    (by change q.journal.depth+2 ≤ 1024; omega) secondPay
    (by change 43000 ≤ q.env.gas - 37; omega)
  change q.env.gas - 37 ≤ v.env.gas + 41616 at left₂
  have path₃ := (path₂.trans d).trans paid₂.path
  have endPath := (doneExact (b := b) paid₂.ready paid₂.cpu).resolve_left (fun low => by
    have := low.1; omega)
  refine ⟨_,run_of_path native path₃ (endPath j),⟨⟨p,q,v,t,probeDone,seen,paid₁,paid₂,rfl⟩,
    rfl,paid₂.ready.pool,paid₂.ready.tally,paid₂.ready.phase,paid₂.ready.asset⟩,?_⟩
  change f.gas ≤ v.env.gas - 13 + 88000
  omega

end FormalEVM.Flash.Client
