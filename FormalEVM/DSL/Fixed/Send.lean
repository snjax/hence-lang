import FormalEVM.DSL.Fixed.Protocol

namespace FormalEVM.DSL.Fixed

/-- Finish a successful action without changing local storage or emitting a log. -/
abbrev unchanged {σ : Type} (s : σ) : Flow (Result σ) :=
  pure {state := s}

/-- Continue only on the single decoded ABI word true. A failed call,
malformed reply, empty return or false result aborts the whole action. -/
def send (req : Request) : Flow Unit :=
  .call req fun
    | .returned [1] => .done ()
    | _ => .fail

def transfer (target dst amount : Nat) : Flow Unit :=
  send ⟨target, ⟨"transfer", [.scalar .address, .scalar .uint], [.scalar .bool], false⟩,
    [dst, amount]⟩

def transferFrom (target owner dst amount : Nat) : Flow Unit :=
  send ⟨target, ⟨"transferFrom", [.scalar .address, .scalar .address, .scalar .uint],
    [.scalar .bool], false⟩, [owner, dst, amount]⟩

end FormalEVM.DSL.Fixed
