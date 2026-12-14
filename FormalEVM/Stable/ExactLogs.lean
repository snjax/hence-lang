import FormalEVM.Stable.SeedReceipt

namespace FormalEVM.Stable
open World World.Execution DSL.Examples.Token
set_option maxRecDepth 15000
set_option maxHeartbeats 700000

def transferLog (asset fromAccount toAccount n : Nat) : EVM.Storage.Log :=
  ⟨asset,[Token.eventTopic "Transfer",fromAccount,toAccount],EVM.write 32 n⟩

variable {p q : Process} {s u : DSL.State} {es : List DSL.Effect}

private theorem accepted {m : DSL.Method} {name : String} {ctx : DSL.Context}
    (found : DSL.Examples.Token.method name = some m)
    (call : DSL.Examples.Token.admits name ctx [] {result := .success 1,trace := es} u) :
    m.toSignature.accepts ctx.args = true := by
  obtain ⟨_,_,_,run⟩ := call
  rw [found] at run
  cases acc : m.toSignature.accepts ctx.args with
  | false => simp [DSL.Method.execute,acc] at run
  | true => rfl

private theorem pulled {caller src dst n : Nat}
    (pay : DSL.Examples.Token.admits "transferFrom" (fromContext s src dst caller n false) []
      {result := .success 1,trace := es} u) :
    es = [.log "Transfer" [src,dst,n]] := by
  have callerOk : caller < 2^160 := of_decide_eq_true pay.2.1
  have wire := accepted from_lookup pay
  rw [DSL.Signature.accepts,show fromMethod.inputs = [.address,.address,.uint] from rfl] at wire
  simp [DSL.Ty.fits,fromContext] at wire
  have result := ((transferFrom_iff pay.2.2.1 callerOk wire.1 wire.2.1 wire.2.2).mp pay).1
  simp only [fromPlan,sendPlan] at result
  repeat' first | split at result | cases result | rfl

private theorem sent {src dst n : Nat}
    (pay : DSL.Examples.Token.admits "transfer" (sendContext s src dst n false) []
      {result := .success 1,trace := es} u) :
    es = [.log "Transfer" [src,dst,n]] := by
  have srcOk : src < 2^160 := of_decide_eq_true pay.2.1
  have wire := accepted send_lookup pay
  rw [DSL.Signature.accepts,show sendMethod.inputs = [.address,.uint] from rfl] at wire
  simp [DSL.Ty.fits,sendContext] at wire
  have result := ((transfer_iff pay.2.2.1 srcOk wire.1 wire.2).mp pay).1
  simp only [sendPlan] at result
  repeat' first | split at result | cases result | rfl

private theorem recorded {e : EVM.Storage.Env} {st : EVM.Storage.State}
    {logs : List EVM.Storage.Log} {src dst n : Nat}
    (h : Token.Trace e st es logs) (ev : es = [.log "Transfer" [src,dst,n]]) :
    logs = st.logs ++ [transferLog e.self src dst n] := by
  rw [ev] at h
  cases h
  rfl

private theorem debitLog {asset : World.Address} {n pc : Nat} {stack : List Nat}
    {m : EVM.Bytes} {k : Token.Scope} {before after final : State}
    (payment : (Batch.pull p.env.sender p.env.owner asset n pc stack m).Payment
      k s u p before after final es) :
    after.ledger.state.logs = before.ledger.state.logs ++
      [transferLog asset.val p.env.sender.val p.env.owner.val n] :=
  recorded payment.trace (pulled (caller := 257) (src := p.env.sender.val) (dst := p.env.owner.val)
    (n := n) (s := s) (u := u) payment.admit)

/-- The two child contracts append precisely one Transfer each, in order.
    The pool's Swap event is emitted later in the publication tail. -/
theorem Batch.SwapPaid.exactLogs {src dst : World.Address} {dy : Nat} {m : EVM.Bytes}
    {ka kb : Token.Scope} {sa sb : DSL.State}
    (h : Batch.SwapPaid ka kb sa sb p q src dst dy m) :
    q.journal.ledger.state.logs = p.journal.ledger.state.logs ++
      [transferLog src.val p.env.sender.val p.env.owner.val (Batch.n p),
       transferLog dst.val 257 p.env.sender.val dy] := by
  obtain ⟨a,b,ea,eb,mid,one,two⟩ := h.payments
  have first := debitLog one
  have second : q.journal.ledger.state.logs = mid.ledger.state.logs ++
      [transferLog dst.val 257 p.env.sender.val dy] :=
    recorded two.trace (sent (src := 257) (dst := p.env.sender.val) (n := dy)
      (s := sb) (u := b) two.admit)
  rw [second,first,List.append_assoc]
  rfl

/-- The final receipt contains exactly four additional log entries, with
    the first transfer scaled to the first token's native unit. -/
theorem Seed.Receipt.exactLogs {k : Scopes} {z : System} {r : Outcome}
    (h : Seed.Receipt k z p r) (loc : AtPool p.env) :
    r.pending.ledger.state.logs = p.journal.ledger.state.logs ++
      [transferLog 30 p.env.sender.val 257 (Batch.n p * 10^12),
       transferLog 40 p.env.sender.val 257 (Batch.n p),
       transferLog 50 p.env.sender.val 257 (Batch.n p),
       seedLog 257 p.env.sender.val (3 * (10^12 * Batch.n p))] := by
  obtain ⟨q,a,b,c,proof⟩ := h
  obtain ⟨ea,eb,ec,m,n,one,two,three⟩ := proof.payments
  rw [proof.logs,debitLog three,debitLog two,debitLog one,loc.fixed]
  simp only [List.append_assoc]
  rfl

end FormalEVM.Stable
