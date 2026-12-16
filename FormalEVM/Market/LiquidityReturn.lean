import FormalEVM.IR.Auto.ServiceReturn
import FormalEVM.IR.Auto.ServiceLimitRun
import FormalEVM.Market.Selection
import FormalEVM.Market.LiquidityGuards
import FormalEVM.Market.LiquidityTerms
import FormalEVM.Market.LiquidityResult

/-! Compose selection, the actual external answers, execution of the parsed
    entry and the settlement receipt without generating a method proof for
    each new name, order or list of price bounds. -/
namespace FormalEVM.Market.Replay
open World World.Execution IR IR.Auto DSL.Exchange.Full
open ServiceReplay (Returned)
open ServiceLiquidityEntry (Method Branch)
open DSL.Exchange.Full.Liquidity (Matches frame)
set_option maxRecDepth 16000
set_option maxHeartbeats 600000
attribute [local irreducible] run project EVM.read

variable {actions : List Nat} {boot body : EVM.Bytes} {base total : Nat} {w : Witness}
  {j : State} {f : Frame} {o : Outcome} {live : LP.Scope} {s t : DSL.State}
  {p : DSL.Service.Program} {words : List Nat}

theorem Chosen.decodedWords {i : EVM.Input} {e : DSL.Service.Endpoint} (c : Chosen p i e) :
    ServiceRoute.route p i = (.named e.name,ServiceRoute.values i.data 4 e.types.length) := by
  obtain ⟨xs,key,dec⟩ := c.args
  rw [(ServiceRoute.decode_iff c.long).mp dec |>.2.2] at key
  exact key

/-- Use the answer from the read prefix and every reply from the payment
    suffix. The two pieces also determine the event trace and final state. -/
theorem LPReceipt.returned
    {addr value sig query mode policy n model event fields shares}
    {name : String} {e : DSL.Service.Entry} {args : List Nat}
    (r : LPReceipt actions f.owner o t (.abi addr value sig query mode policy)
      n model words event fields shares)
    (program : p.valid = true ∧ p.base.contract = DSL.Exchange.contract)
    (env : (Exchange.ambient j f).Valid) (valid : DSL.Exchange.Valid s)
    (clean : DSL.Ambient.Clean s)
    (bytes : o.exit = .returned (words.flatMap (EVM.write 32)))
    (key : ServiceRoute.route p (Pure.input f) = (.named name,args))
    (found : Market.Liquidity.Replay.Agrees (p.method name) e)
    (execute : ∀ rs, sig.output.fits n = true →
      Matches (Exchange.ambient j f) s
        (e.execute f.value (frame (Exchange.ambient j f) s f.sender.val args f.readOnly)
          (.abi (.returned n) :: rs))
        (model rs [.call (.abi addr value sig query mode policy) (.abi (.returned n))])) :
    Returned p j f s o t := by
  obtain ⟨_,seen,rs,calls,logs,read,_,_,post⟩ := r
  obtain ⟨actual,lookup,same⟩ := found
  have outcome := execute rs read.firstFits
  rw [← same] at outcome
  unfold Returned
  rw [key]
  exact ⟨_,_,_,ServiceLimits.entry_admits program.2 program.1 lookup env clean valid
    f.sender.isLt outcome post,bytes⟩

/-- The generated layout can choose a different selector and a different list
    of price tests on every compilation. All inputs come from the decoded
    frame. No guessed name, answer, price or output is a premise. -/
theorem Checked.liquidityReturned {m : Method}
    (h : Checked actions boot body base total w)
    (src : DSL.Service.Translation actions imports p)
    (selected : Chosen p (Pure.input f) (m.endpoint w.issueName w.burnName))
    (rep : Exchange.Represents live (project j f.owner) s)
    (env : (Exchange.ambient j f).Valid) (valid : DSL.Exchange.Valid s)
    (clean : DSL.Ambient.Clean s)
    (bytes : o.exit = .returned (words.flatMap (EVM.write 32)))
    (effect : LiquidityResult actions w p live j f s o t m words) :
    Returned p j f s o t := by
  have program := h.program src
  have guards := AdmittedLP.guards effect.resize.2.2.1 rep
  have bill := effect.accounting
  have scope := Market.Liquidity.Replay.Source.bounded h.liquidity.parsed
  let i := Pure.input f
  have fit (k : Nat) : Token.arg i k < 2^256 := EVM.read_lt 32 (i.data.drop k)
  cases m with
  | issue =>
    have key : ServiceRoute.route p i = (.named w.issueName,
        [Token.arg i 4,Token.arg i 36,Token.arg i 68]) := selected.decodedWords
    simp only [Method.branch] at guards bill
    split at guards <;> rename_i branch
    · rw [ite_eq_left branch] at bill
      obtain ⟨_,_,_,r⟩ := bill
      apply LPReceipt.returned r program env valid clean bytes key effect.issue
      exact fun _ _ => LiquidityTerms.seed env clean valid f.sender.isLt (fit 4) (fit 36) (fit 68) guards
    · rw [ite_eq_right branch] at bill
      obtain ⟨_,_,_,price,holds,fits,_,_,r⟩ := bill
      apply LPReceipt.returned r program env valid clean bytes key effect.issue
      rw [effect.writable] at r ⊢
      exact fun _ reply => LiquidityTerms.add env clean valid f.sender.isLt (fit 4) (fit 36)
        (fit 68) guards (of_decide_eq_true reply) price
        (ServiceLimits.inScope.decoded (i := i) scope.1 rfl) holds fits
  | burn =>
    have key : ServiceRoute.route p i = (.named w.burnName,
        [Token.arg i 4,Token.arg i 36,Token.arg i 68,Token.arg i 100]) := selected.decodedWords
    obtain ⟨_,_,_,price,holds,funded,_,_,r⟩ := bill
    apply LPReceipt.returned r program env valid clean bytes key effect.burn
    exact fun _ reply => LiquidityTerms.remove env clean valid f.sender.isLt (fit 4) (fit 36)
      (fit 68) (fit 100) guards (of_decide_eq_true reply) price
      (ServiceLimits.inScope.decoded (i := i) scope.2 rfl) holds funded

end FormalEVM.Market.Replay
