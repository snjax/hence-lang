import FormalEVM.Exchange.LocalSpec
import FormalEVM.Exchange.Observation
import FormalEVM.Market.Frame

namespace FormalEVM.Market
open World World.Execution
open World.Calls (precompile)
open Exchange
set_option maxHeartbeats 600000
set_option maxRecDepth 32000

variable {j : State} {f : Frame} {live : LP.Scope} {m : Method} {s : DSL.State}

def LocalAgreement (live : LP.Scope) (j : State) (f : Frame) (m : Method) (s : DSL.State) :=
  let e := context j f
  let i := Pure.input f
  let r := localResult s e i m
  (∀ out t, DSL.Exchange.Full.program.guardedAdmits false false (.named (method m).name)
    (ambient j f) (localContext s e i m) [] out t ↔
    out = DSL.Service.liftOutcome (method m).output r.1 ∧ t = r.2) ∧
  LocalEffectAt 115 live j f m s r

/-- Local methods do not acquire the guard. They still reject calls made
    while another method owns it. The ambient fields come from this frame. -/
theorem localAgreement (native : precompile f.codeAt = false) (img : j.ledger.code f.codeAt = code)
    (free : j.ledger.state.transient f.owner 0 = 0) (eth : j.ledger.balance f.owner < EVM.modulus)
    (internal : localCall m) (ok : Decodes m (Pure.input f))
    (v : DSL.Exchange.Valid s) (clean : DSL.Ambient.Clean s)
    (rep : Represents live (project j f.owner) s) (sep : LP.Separate live)
    (used : Uses live (context j f) (Pure.input f) m) :
    LocalAgreement live j f m s := by
  obtain ⟨out,t,spec,ran⟩ := localFrame native img free internal ok v rep sep used
  have eq : (out,t) = localResult s (context j f) (Pure.input f) m :=
    (local_iff internal ok f.sender.isLt v).mp ((spec _ _).mpr rfl)
  rw [eq] at ran
  have zero : (ambient j f).value = 0 := ok.2.1.1
  have fit : (ambient j f).Valid :=
    ⟨f.owner.isLt,eth,j.ledger.state.timestamp.isLt,by rw [zero]; exact Nat.zero_le _⟩
  refine ⟨localSpec v clean fit zero internal ok f.sender.isLt ?_,ran⟩
  generalize localResult _ _ _ _ = r at ran ⊢
  cases ran with
  | success _ _ post _ _ _ => exact post clean
  | _ => exact clean

end FormalEVM.Market
