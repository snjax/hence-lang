import FormalEVM.DSL.Ledger.Journal
import FormalEVM.Proof.Ledger.Package

/- Read only the logs appended in this call. A new transaction can have
   a fresh substate even when its persistent balances came from an old one. -/
namespace FormalEVM.Proof.Ledger
open EVM DSL.Ledger IR.Ledger
open Token (arg)
set_option maxRecDepth 8000
set_option maxHeartbeats 1000000

def decode (l : Storage.Log) : Option DSL.Effect :=
  match l.topics with
  | [tag,a,b] =>
    if l.data.length ≠ 32 then none
    else if tag = LP.topic "Transfer" then some (.log "Transfer" [a,b,read 32 l.data])
    else if tag = LP.topic "Approval" then some (.log "Approval" [a,b,read 32 l.data])
    else none
  | _ => none

def recorded (self : Nat) (entry final : Storage.State) :=
  (final.logs.drop entry.logs.length).filterMap fun l =>
    if l.address = self then decode l else none

private theorem distinct : LP.topic "Approval" ≠ LP.topic "Transfer" := by decide +kernel

private theorem word {n : Nat} (h : n < 2^256) : read 32 (write 32 n) = n := by
  rw [read_write, Nat.mod_eq_of_lt]
  exact h

variable {e : Storage.Env} {st u : Storage.State} {i : Input}
  {trace : List DSL.Effect} {f : Portion}

theorem recorded_empty {self : Nat} (h : u.logs = st.logs) : recorded self st u = [] := by
  simp [recorded,h]

theorem recorded_lp (logs : LP.Emitted e st trace u.logs)
    (standard : ∀ item ∈ trace, Journal.Standard item) : recorded e.self st u = trace := by
  generalize eq : u.logs = ls at *
  cases logs with
  | none => exact recorded_empty eq
  | @event name a b n declared =>
    simp [recorded,eq]
    have valid := standard _ (List.mem_cons_self ..)
    simp [DSL.LP.contract] at declared
    rcases declared with rfl | rfl <;>
      simp [Journal.Standard] at valid <;> simp [decode,word valid,distinct]

theorem recorded_split (safe : f.safe g = true) :
    recorded e.self st (Split.commit st e i (f.value (arg i 68))) =
      (Distribute.success e.caller (arg i 4) (arg i 36) (arg i 68)
         (f.value (arg i 68))).trace := by
  have h : arg i 68 < 2^256 := read_lt 32 _
  have cap := Portion.bound safe (arg i 68)
  have cut := word (Nat.lt_of_le_of_lt cap h)
  have net := word (Nat.lt_of_le_of_lt (Nat.sub_le (arg i 68) (f.value (arg i 68))) h)
  unfold recorded
  change (((st.logs ++ [_]) ++ [_]).drop st.logs.length).filterMap _ = _
  simp [decode,cut,net,Distribute.success]

end FormalEVM.Proof.Ledger
