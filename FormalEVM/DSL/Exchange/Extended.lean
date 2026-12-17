import FormalEVM.DSL.Exchange.Program
import FormalEVM.DSL.Exchange.Quote
import FormalEVM.DSL.Service.Include
import FormalEVM.DSL.Service.Route

namespace FormalEVM.DSL.Exchange.Full

theorem inherited {a : Ambient} {c : Context} {name : String} {m : Method}
    {rs : List Reply} {out : Service.Outcome} {t : State}
    (found : contract.method name = some m) (zero : a.value = 0) :
    program.admits (.named name) a c (rs.map Service.Answer.abi) out t ↔
    ∃ old, a.admits contract name c rs old t ∧ out = Service.liftOutcome m.output old :=
  Service.Program.base_iff valid Exchange.valid found zero

theorem quote_iff {a : Ambient} {s t : State} {caller n : Nat} {static : Bool} {o : Service.Outcome}
    (ok : a.Valid) (zero : a.value = 0) (clean : Ambient.Clean s) (h : Valid s)
    (sender : caller < 2^160) (fits : n < 2^256) (d : Direction) (e : Exact) (rs : List Reply) :
    program.admits (.named (quoteName d e)) a {sender := caller,args := [n],read := s,static}
      (rs.map Service.Answer.abi) o t ↔
    (quoteResult (a.inject s) d e n rs).map (Service.liftOutcome .uint) = some o ∧ t = s := by
  have found : contract.method (quoteName d e) = some (quote d e) := by cases d <;> cases e <;> rfl
  have output : (quote d e).output = .uint := by cases d <;> cases e <;> rfl
  rw [inherited found zero]
  simp only [quote_ambient ok clean h sender fits,output,Option.map_eq_some_iff]
  exact ⟨fun ⟨o,⟨run,equal⟩,lifted⟩ => ⟨⟨o,run,lifted.symm⟩,equal⟩,
    fun ⟨⟨o,run,lifted⟩,equal⟩ => ⟨o,⟨run,equal⟩,lifted.symm⟩⟩

theorem abi_shape : program.endpoints.length = 34 ∧ program.receive.isSome = true ∧
    (program.endpoints.take 16).map (·.canonical) = contract.methods.map (·.canonical) :=
  by decide +kernel

end FormalEVM.DSL.Exchange.Full
