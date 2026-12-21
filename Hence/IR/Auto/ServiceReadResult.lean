import Hence.IR.Auto.ServiceRouteHistory

/-! A successfully consumed ABI answer rules out rejection of that
    STATICCALL. Use the declared imports for the output type. On a
    selector collision accept any matching declaration, so ambiguous
    replies can never become false reports of rejection. -/
namespace Hence.IR.Auto.ServiceReadResult
open World DSL.Service
open ServiceRouteSource

def signatures (deps : Imports) : List DSL.Signature :=
  ((deps.base.interfaces ++ deps.interfaces).flatMap (·.2.functions)).filter
    (·.mutability != .nonpayable)

def accepts (types : List DSL.Signature) (data : Bytes) (ex : Exit) : Bool :=
  types.any fun sig =>
    EVM.write 4 (EVM.methodID sig.canonical) == data.take 4 &&
      match Wire.decode sig.output ex with
      | .value _ => true
      | _ => false

def acknowledged (types : List DSL.Signature) : Effect → Bool
  | .call (.abi _ _ sig ..) (.abi (.returned _)) => decide (sig ∈ types)
  | _ => false

theorem accepted {types : List DSL.Signature} {req ans pool o}
    (ack : acknowledged types (.call req ans) = true)
    (matched : matchRead pool req ans o = true) :
    accepts types o.frame.data o.exit = true := by
  cases req <;> cases ans <;> try contradiction
  rename_i kind
  cases kind <;> try contradiction
  rename_i sig _ _ _ n
  obtain ⟨_,_,msg,_,_,_,_,ret⟩ := of_decide_eq_true matched
  apply List.any_eq_true.mpr
  refine ⟨sig,of_decide_eq_true ack,Bool.and_eq_true_iff.mpr ⟨?_,?_⟩⟩
  · simp only [ServiceRoute.message,Bind.bind,Option.bind] at msg
    split at msg
    · contradiction
    next payload _ =>
      have bytes := (Prod.mk.inj (Option.some.inj msg)).1
      rw [← bytes,List.take_left' (EVM.write_length 4 _)]
      simp
  · cases observed : Wire.decode sig.output o.exit <;> simp [observed,Wire.Decoded.reply] at ret ⊢

end Hence.IR.Auto.ServiceReadResult
