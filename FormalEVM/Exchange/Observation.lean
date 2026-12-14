import FormalEVM.Exchange.Frame
import FormalEVM.Exchange.Reserve
import FormalEVM.DSL.Exchange.Extended

namespace FormalEVM.Exchange
open World World.Execution
open DSL.Exchange (Direction Exact)
open Token (arg)
set_option maxRecDepth 12000
set_option maxHeartbeats 600000

def ambient (j : State) (f : Frame) : DSL.Ambient :=
  ⟨f.owner.val,j.ledger.balance f.owner,j.ledger.state.timestamp.val,f.value⟩

def amount (f : Frame) := arg (Pure.input f) 4

theorem amountFits (f : Frame) : amount f < EVM.modulus :=
  EVM.read_lt 32 _

/-- Both the running subset and its parent service have exactly this
    result, trace and persistent state for the observed replies. -/
def Specifies (j : State) (f : Frame) (s : DSL.State) (d : Direction) (t : Exact)
    (rs : List DSL.Reply) (expected : DSL.Outcome) : Prop :=
  let ctx : DSL.Context := {sender := f.sender.val,args := [amount f],read := s,static := f.readOnly}
  let name := DSL.Exchange.quoteName d t
  (∀ o u, (ambient j f).admits DSL.Exchange.program.contract name ctx rs o u ↔
    o = expected ∧ u = s) ∧
  (∀ o u, DSL.Exchange.Full.program.admits (.named name) (ambient j f) ctx
    (rs.map DSL.Service.Answer.abi) o u ↔ o = DSL.Service.liftOutcome .uint expected ∧ u = s)

variable {j : State} {f : Frame} {s : DSL.State} {d : Direction} {t : Exact}

theorem specifies (ok : Decodes (quoteMethod d t) (Pure.input f))
    (eth : j.ledger.balance f.owner < EVM.modulus)
    (clean : DSL.Ambient.Clean s) (v : DSL.Exchange.Valid s)
    {rs : List DSL.Reply} {expected : DSL.Outcome}
    (model : DSL.Exchange.quoteResult ((ambient j f).inject s) d t (amount f) rs = some expected) :
    Specifies j f s d t rs expected := by
  have zero : (ambient j f).value = 0 := ok.2.1.1
  have fit : (ambient j f).Valid :=
    ⟨f.owner.isLt,eth,j.ledger.state.timestamp.isLt,by rw [zero]; exact Nat.zero_le _⟩
  constructor
  · intro o u
    rw [show DSL.Exchange.program.contract = DSL.Exchange.contract by rfl,
      DSL.Exchange.quote_ambient fit clean v f.sender.isLt (amountFits f),model,Option.some.injEq]
    exact and_congr eq_comm Iff.rfl
  · intro o u
    rw [DSL.Exchange.Full.quote_iff fit zero clean v f.sender.isLt (amountFits f),model,
      Option.map_some,Option.some.injEq]
    exact and_congr eq_comm Iff.rfl

theorem zeroSpec (ok : Decodes (quoteMethod d t) (Pure.input f))
    (eth : j.ledger.balance f.owner < EVM.modulus)
    (clean : DSL.Ambient.Clean s) (v : DSL.Exchange.Valid s) (z : amount f = 0) :
    Specifies j f s d t [] ⟨.failure .empty,[]⟩ :=
  specifies ok eth clean v (by simp [DSL.Exchange.quoteResult,z])

/-- The actual owner is supplied by ADDRESS. No token address or
    balance is received from the caller. -/
theorem observedRequest {token : Address} (slot : DSL.Exchange.token s = token.val)
    (r : DSL.Reply) :
    DSL.Exchange.effect ((ambient j f).inject s) r =
      .call token.val DSL.Exchange.balanceOf [f.owner.val] .abi .closed r := by
  rw [← slot]
  rfl

end FormalEVM.Exchange
