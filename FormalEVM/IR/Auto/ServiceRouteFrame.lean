import FormalEVM.IR.Auto.ServiceRouteBudget
import FormalEVM.IR.Auto.ServiceRouteTiming
import FormalEVM.IR.Auto.ServiceStaticGas

/-! Sufficient funding for routed trades from byte zero to the price kernel.
    A run with a registry lookup carries the actual read and child receipt.
    The guarded suffix may require additional bounds on the final observations. -/
namespace FormalEVM.IR.Auto
open EVM World.Execution ServiceReplay ServiceSwapGas
open World hiding Bytes
open ServiceQuotes (ChildBudget)
set_option maxRecDepth 16000
set_option maxHeartbeats 600000

variable {c : Limits} {b : ChildBudget} {j : State} {f : World.Frame}
  {token factory : Address} {tail fee reject pc : Nat} {P : Option Outcome → Prop}
  {code : Bytes}

namespace ServiceRoutes
open ServiceTrades (GuardCosts)
variable {sites : Sites} {r : Hop} {find gas : Nat}
  {pr : Process} {peer recipient : Address}

/-- Cost of lock test, timed ABI guard, lock write, optional registry
    read, post-lookup tests, and the supplied budget from the price site. -/
def frameBudget (q : Bucket.Plan) (hs : List Header) (costs : GuardCosts)
    (r : Hop) (b : ChildBudget) (tail : Nat) :=
  115 + prefixCost q hs costs r + max 5
    (105 + (if r.lookup then 17 else 11) + resolveBudget r b (sharedCost costs r + max 5 tail))

variable {raw : List Nat} {deps : DSL.Service.Imports} {prog : DSL.Service.Program}
  {q : Bucket.Plan} {ts : Targets} {receiver query collect : Nat} {hs : List Header}
  {rs : List Decoder} {hops : List Hop} {settlements : Settlements} {costs : GuardCosts}

/-- Endpoint-independent rule from the actual world entry point. The
    continuation sees the original selector and the post-lookup state.
    The factory meter applies to observations including any nested calls. -/
theorem frameFunded
    (exec : Execution raw deps code q ts receiver hs rs hops find sites query collect settlements)
    (timed : Priced code (GatedBucket.rejectPC q) hops costs)
    (registry : ServiceFind.Certificate code (GatedBucket.rejectPC q) find gas
      (sites .input).1 (sites .output).1)
    (src : DSL.Service.Translation raw deps prog) (mem : r ∈ hops)
    (hit : Region.sig (Pure.input f) = ServiceRoute.tag r.endpoint)
    (img : j.ledger.code f.codeAt = code) (native : World.Calls.precompile f.codeAt = false)
    (owner : f.codeAt = f.owner) (cash : j.ledger.balance f.owner < modulus)
    (slot : (project j f.owner).current 0 = token.val)
    (lookup : r.lookup = true → (project j f.owner).current Market.Find.slot = factory.val)
    (known : r.lookup = true → c.bounded → b.isSome)
    (next : ∀ proc peer to, Ready code sites j f r token peer to proc →
      Region.sig (snapshot proc).input = ServiceRoute.tag r.endpoint →
      P (eval j proc) → Funded c token proc tail (eval j proc))
    (ok : P (World.Execution.run j f))
    (meter : r.lookup = true → ServiceStaticGas.Metered b factory (World.Execution.run j f)) :
    Funded c token (start j f) (frameBudget q hs costs r b tail) (World.Execution.run j f) := by
  let d := snapshot (start j f)
  let g := prefixCost q hs costs r
  let p := atEntry j f g r.reader.finish (r.stack d)
  let Q := fun o => P o ∧ (r.lookup = true → ServiceStaticGas.Metered b factory o)
  obtain ⟨_,_,_,_,path⟩ := timedPrefix (d:=d) exec.toCertificate src mem hit timed
  unfold frameBudget
  refine path.underFundedMax (P:=Q) registry.gate img native ?_ ⟨ok,meter⟩
  intro pass _
  change Q (eval j p) → Funded c token p _ (eval j p)
  rw [(exec.paths r mem).eval (p:=p) img rfl j]
  unfold Hop.proceed
  split
  next static => exact fun _ => stopped (.inl static)
  next write =>
    have suffix := arrivalFunded (b:=b) (c:=c) (P:=P) (tail:=tail)
      (exec.paths r mem) (timed.shared r mem) registry img owner cash slot lookup
      (eq_of_beq (List.all_eq_true.mp exec.connected r mem)) pass.2
      (exec.toCertificate.addresses src mem d f.sender.isLt pass.2)
      (Bool.eq_false_iff.mpr write) g known
      (fun t a dst ready => next t a dst ready (by rw [ready.snap]; exact hit))
    exact ServicePeerGas.underTimed (P:=Q) (p:=p) (q:=r.arrival find p)
      (j:=j) (fee:=105 + if r.lookup then 17 else 11)
      (fun both => suffix both.1 both.2) rfl rfl (by simp only [Hop.arrival,Gate.acquire,
        Gate.write,World.Execution.next,Nat.sub_sub])

end ServiceRoutes
end FormalEVM.IR.Auto
