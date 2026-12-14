import FormalEVM.Token.History
import FormalEVM.Token.MoveBound

namespace FormalEVM.Token.External
open EVM
open DSL.Examples.Token (Reachable)

/-- A metadata change may alter the result of a read, never of a write. A
    read has a certified ABI encoding, no effects and the same logical state.
    Reads of balances and allowances must still report the exact stored value. -/
def ViewValue (m : Method) (i : Input) (s : DSL.State) (v : Nat) : Prop :=
  match m with
  | .balanceOf => v = s (DSL.Examples.Token.bal (arg i 4))
  | .allowance => v = s (DSL.Examples.Token.limit (arg i 4) (arg i 36))
  | .totalSupply => v = DSL.Examples.Token.supply
  | .name | .symbol | .decimals => True
  | _ => False

inductive Reported (image : Bytes) (keys : Scope) (a : Message)
    (st : Storage.State) (s : DSL.State) : DSL.State → Prop where
  | plain {t} (explanation : Explains image keys a st s t) : Reported image keys a st s t
  | view {m v} (ok : Decodes m a.input)
      (read : (method m).output ≠ .bool) (exactRead : ViewValue m a.input s v)
      (receipt : ReceiptFor image keys (method m).output a.input a.env st s
        {result := .success v} s) : Reported image keys a st s s

def Complete (image : Bytes) (i : Input) (e : Storage.Env) (entry : Storage.State) :=
  (Storage.run image i e MaxGas.reserve entry).1 ≠ .exception

/-- Interface used by a pool. Each implementation supplies receipts for the
    actual bytes, including all child budgets and the effects of direct calls. -/
structure Profile (image : Bytes) : Prop where
  methodCorrect : ∀ {keys : Scope} {i : Input} {e : Storage.Env} {st : Storage.State}
    {s : DSL.State} (m : Method), Decodes m i → Reachable s → e.caller < 2^160 →
      Represents keys st s → Covers keys i e m → (method m).output = .bool →
      MatchesMethod image keys m i e st s
  reported : ∀ {keys : Scope} {a : Message} {st : Storage.State} {s : DSL.State},
    Reachable s → Represents keys st s → a.Supported keys →
    ∃ t, Reported image keys a st s t
  transfer : ∀ {i : Input} {e : Storage.Env}, Decodes .transfer i → ∀ st,
    e.caller ≠ 0 → e.static = false → Complete image i e st
  transferFrom : ∀ {i : Input} {e : Storage.Env}, Decodes .transferFrom i → ∀ st : Storage.State,
    e.caller ≠ 0 → e.static = false → st.current (allowanceSlot (arg i 4) e.caller) < 2^256 →
    Complete image i e st

theorem standard : Profile code where
  methodCorrect m ok valid caller rep cover _ := Token.methodCorrect m ok valid caller rep cover
  reported := by
    intro keys a st s valid rep support
    rcases certified keys a.input a.env st s valid support.1 rep support.2
      with ⟨bad,path⟩|⟨m,ok,only,out,t,spec,receipt⟩
    · exact ⟨_,.plain (.rejected bad path)⟩
    · exact ⟨_,.plain (.decoded ok only spec receipt)⟩
  transfer := MaxGas.transfer
  transferFrom := MaxGas.transferFrom

end FormalEVM.Token.External
