import FormalEVM.DSL.Exchange.State
import FormalEVM.DSL.Exchange.Price

namespace FormalEVM.DSL.Exchange

def response (s : State) (d : Direction) (e : Exact) (n : Nat) : Reply → Result
  | .returned reserve =>
    if reserve < 2^256 then ordered d e (s (.scalar "$balance")) reserve n
    else .failure .empty
  | .reverted | .malformed => .failure .empty

def effect (s : State) (reply : Reply) : Effect :=
  .call (token s) balanceOf [s (.scalar "$self")] .abi .closed reply

/-- No query is made for zero amount. A nonzero amount has exactly
    one observed reply, including on token failure or price overflow. -/
def quoteResult (s : State) (d : Direction) (e : Exact) (n : Nat)
    (rs : List Reply) : Option Outcome :=
  if n = 0 then
    if rs.isEmpty then some ⟨.failure .empty,[]⟩ else none
  else
    match rs with
    | [reply] => some ⟨response s d e n reply,[effect s reply]⟩
    | _ => none

private theorem splitTwo {m : Method} {c : Context} {a b : Rule} {tail : List Rule}
    (args : m.toSignature.accepts c.args = true) (body : m.body = a :: b :: tail)
    (rs : List Reply) :
    m.execute c rs = (do
      let f ← Frame.step c {pending := rs} a
      let g ← Frame.step c f b
      m.finish c tail g) := by
  simp [Method.execute,args,body,List.foldlM_cons,Option.bind_assoc,Method.finish]

variable {s t : State} {caller n : Nat} {static : Bool} {out : Outcome}

private theorem signature (d : Direction) (e : Exact) (fits : n < 2^256) :
    (quote d e).toSignature.accepts [n] = true := by
  cases d <;> cases e <;> simp [quote,priceMethod,Signature.accepts,Ty.fits,fits]


set_option maxHeartbeats 1500000 in
theorem quote_exec (h : Valid s) (fits : n < 2^256)
    (d : Direction) (e : Exact) (rs : List Reply) :
    (quote d e).execute {sender := caller,args := [n],read := s,static} rs =
      (quoteResult s d e n rs).map fun o => {toOutcome := o} := by
  rw [splitTwo (signature d e fits) (body d e)]
  have self := h.metadata.self
  have target := h.metadata.token
  unfold token at target
  by_cases z : n = 0
  · simp [Frame.step,demand,Frame.apply,enabled,Expr.eval,z,Frame.fail,Failure.fromNotice,
      Method.finish_stopped,Frame.close,quoteResult]
  · have pos := Nat.pos_of_ne_zero z
    cases rs with
    | nil =>
      simp [Frame.step,demand,Frame.apply,enabled,Expr.eval,z,pos,query,balanceOf,Frame.interact,
        Expr.output,Ty.fits,self,target,wireArgs,quoteResult]
    | cons r rs =>
      cases r with
      | returned value =>
        by_cases ok : value < 2^256
        · simp [Frame.step,demand,Frame.apply,enabled,Expr.eval,pos,query,balanceOf,Frame.interact,
            Expr.output,Ty.fits,self,target,wireArgs,ok,Method.finish_checks _ (checks d e)]
          rw [arithmetic d e _ n value rfl rfl]
          cases rs <;> simp [quoteResult,response,z,ok,effect,token,balanceOf]
        · cases rs <;> simp [Frame.step,demand,Frame.apply,enabled,Expr.eval,z,pos,query,balanceOf,
            Frame.interact,Expr.output,Ty.fits,self,target,wireArgs,ok,Frame.fail,
            Method.finish_stopped,Frame.close,quoteResult,response,effect,token]
      | _ =>
        cases rs <;> simp [Frame.step,demand,Frame.apply,enabled,Expr.eval,z,pos,query,balanceOf,
          Frame.interact,Expr.output,Ty.fits,self,target,wireArgs,Frame.fail,
          Method.finish_stopped,Frame.close,quoteResult,response,effect,token]

theorem quote_iff (h : Valid s) (sender : caller < 2^160) (fits : n < 2^256)
    (d : Direction) (e : Exact) (rs : List Reply) :
    contract.admits (quoteName d e) {sender := caller,args := [n],read := s,static} rs out t ↔
      quoteResult s d e n rs = some out ∧ t = s := by
  have look : contract.method (quoteName d e) = some (quote d e) := by cases d <;> cases e <;> rfl
  have same (p : Outcome) : (Plan.mk p []).realizes contract s t ↔ t = s := by
    unfold Plan.realizes
    cases p.result with
    | failure => exact eq_comm
    | success =>
      constructor
      · exact fun ⟨eq,_⟩ => funext fun k => eq.frame (by simp)
      · rintro rfl; exact ⟨fun k => by simp [equation,Equation.holds],h.pre⟩
  simp only [Contract.admits,valid,Ty.fits,decide_eq_true_eq,sender,h.pre,true_and,look,
    quote_exec h fits]
  cases quoteResult s d e n rs <;> simp [same,eq_comm]

theorem quote_ambient {a : Ambient} (ok : a.Valid) (clean : Ambient.Clean s) (h : Valid s)
    (sender : caller < 2^160) (fits : n < 2^256) (d : Direction) (e : Exact) (rs : List Reply) :
    a.admits contract (quoteName d e) {sender := caller,args := [n],read := s,static} rs out t ↔
      quoteResult (a.inject s) d e n rs = some out ∧ t = s := by
  simp only [Ambient.admits,ok,clean,true_and,quote_iff (h.inject ok) sender fits]
  exact ⟨fun ⟨ht,r,eq⟩ => ⟨r,(Ambient.inject_eq ht clean).mp eq⟩,
    fun ⟨r,eq⟩ => ⟨eq.symm ▸ clean,r,congrArg a.inject eq⟩⟩

end FormalEVM.DSL.Exchange
