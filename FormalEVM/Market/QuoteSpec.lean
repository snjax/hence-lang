import FormalEVM.Market.QuoteBody
import FormalEVM.Exchange.AtCall
import FormalEVM.DSL.Service.Guard

namespace FormalEVM.Market.Quote
open World World.Execution
open DSL.Exchange (Direction Exact ordered)
open Exchange.Answer (answer discharge)
set_option maxRecDepth 32000
set_option maxHeartbeats 650000
variable {p q : Process} {a : Outcome} {token : Address} {n : Nat} {d : Direction} {e : Exact}

open Exchange (quoteMethod Decodes amount ambient expected)
variable {j : State} {f : Frame} {s : DSL.State} {scope : LP.Scope}
attribute [local irreducible] amount landing EVM.read Token.arg fee entry Query.fee
  Query.ready Query.finish Query.entry Query.child Exchange.method IR.StaticABI.Decodes

/-- Both the public method and its logical read use the caller, static bit
    and owner from this frame, including a nested or self-call. -/
def Admits (j : State) (f : Frame) (s : DSL.State) (d : Direction) (e : Exact)
    (rs : List DSL.Reply) (out : DSL.Outcome) : Prop :=
  let ctx : DSL.Context := {sender := f.sender.val,args := [amount f],read := s,static := f.readOnly}
  ∀ o t, DSL.Exchange.Full.program.guardedAdmits false false (.named (DSL.Exchange.quoteName d e))
    (ambient j f) ctx (rs.map DSL.Service.Answer.abi) o t ↔ o = DSL.Service.liftOutcome .uint out ∧ t = s

theorem guardedSpec {rs : List DSL.Reply} {out : DSL.Outcome}
    (h : Exchange.Specifies j f s d e rs out) : Admits j f s d e rs out := h.2

def Model (j : State) (f : Frame) (s : DSL.State) (token : Address)
    (d : Direction) (e : Exact) (ex : Exit) : Prop :=
  let r := (Wire.decode .uint ex).reply
  let out := expected j f s d e ex
  Admits j f s d e [r] out ∧
    (DSL.Service.liftOutcome .uint out).trace = [.call (Request.read token f.owner) (.abi r)]

def Agreement (j : State) (f : Frame) (s : DSL.State) (token : Address)
    (d : Direction) (e : Exact) : Prop :=
  let n := amount f
  let g := 115 + fee (Pure.input f)
  if n = 0 then
    Admits j f s d e [] ⟨.failure .empty,[]⟩ ∧ run j f = Gate.rejected j (start j f) (g+5)
  else if f.gas < g then run j f = some ⟨j,.exception,0,[]⟩
  else Resolution j (entry j f d e) token d e n (Model j f s token d e) (run j f)

private theorem entryContext (j : State) (f : Frame) (d : Direction) (e : Exact) :
    (entry j f d e).journal = j ∧ (entry j f d e).env.owner = f.owner := by
  have staged (g : Nat) (b : EVM.Frame) :
      (next (start j f) g b j).journal = j ∧ (next (start j f) g b j).env.owner = f.owner :=
    ⟨rfl,rfl⟩
  unfold entry
  exact staged _ _

/-- From PC zero for each quote. The only unknown execution is exactly the
    nested balance query, whose complete supported call tree is static. -/
theorem agreement (native : Calls.precompile f.codeAt = false) (img : j.ledger.code f.codeAt = code)
    (free : j.ledger.state.transient f.owner 0 = 0) (eth : j.ledger.balance f.owner < EVM.modulus)
    (ok : Decodes (quoteMethod d e) (Pure.input f)) (v : DSL.Exchange.Valid s)
    (clean : DSL.Ambient.Clean s) (rep : Exchange.Represents scope (project j f.owner) s) :
    Agreement j f s ⟨DSL.Exchange.token s,v.metadata.token⟩ d e := by
  let target : Address := ⟨DSL.Exchange.token s,v.metadata.token⟩
  have eq := beginFrame native img free ok
  unfold Agreement
  dsimp only
  rw [eq]
  unfold route
  split
  next zero => exact ⟨guardedSpec (Exchange.zeroSpec ok eth clean v zero),rfl⟩
  next pos =>
    split
    · rfl
    have cpu := cpuEq j f d e
    rw [ite_eq_right pos] at cpu
    obtain ⟨ledger,owner⟩ := entryContext j f d e
    refine body ((entryImage j f d e).trans img) cpu ?_ ?_ (Exchange.amountFits f)
      (Nat.pos_of_ne_zero pos) ?_ j
    · rw [ledger,owner]
      exact rep.token
    · rw [ledger,owner]
      exact eth
    · intro ex
      refine ⟨guardedSpec (Exchange.observedSpec ok eth clean v pos ex),?_⟩
      unfold expected
      rw [Exchange.observedRequest (token:=target) rfl]
      rfl

end FormalEVM.Market.Quote
