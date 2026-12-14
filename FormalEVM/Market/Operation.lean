import FormalEVM.Market.QuoteSpec
import FormalEVM.Market.Direct.ABI
import FormalEVM.Market.Direct.Entry
import FormalEVM.Market.Route.ABI
import FormalEVM.Market.Liquidity.ABI

namespace FormalEVM.Market
open IR DSL.Service
open DSL.Exchange (Direction Exact)
open DSL.Exchange.Full (program)
open Examples.ExchangeRouter (signatures)
set_option maxRecDepth 64000
set_option maxHeartbeats 3200000

/-- Only the named entry points. The empty-calldata exchange does not
    participate in the selector search. -/
inductive Operation
  | base (m : Exchange.Method)
  | liquidity (deposit : Bool)
  | direct (side : Direction) (exact : Exact) (sendTo : Bool)
  | routed (k : Route.Kind)
  deriving DecidableEq

namespace Operation

def endpoint : Operation → Endpoint
  | .base m => ServiceRoute.endpoint (Exchange.method m)
  | .liquidity add => Liquidity.endpoint add
  | .direct side e to => (Direct.Named.arm side e to).endpoint
  | .routed k => k.endpoint

def pc : Operation → Nat
  | .base m => (arm m).pc
  | .liquidity add => if add then 1501 else 1774
  | .direct side e to => (Direct.Named.arm side e to).pc
  | .routed k => k.pc

def row (x : Operation) : Bucket.Method := ⟨ServiceRoute.tag x.endpoint,x.pc⟩

def all : List Operation :=
  [.base .setup,.liquidity true,.liquidity false,
   .direct .ethToToken .input false,.direct .ethToToken .input true,
   .direct .ethToToken .output false,.direct .ethToToken .output true,
   .direct .tokenToEth .input false,.direct .tokenToEth .input true,
   .direct .tokenToEth .output false,.direct .tokenToEth .output true,
   .routed ⟨.token,.input,false⟩,.routed ⟨.token,.input,true⟩,
   .routed ⟨.token,.output,false⟩,.routed ⟨.token,.output,true⟩,
   .routed ⟨.exchange,.input,false⟩,.routed ⟨.exchange,.input,true⟩,
   .routed ⟨.exchange,.output,false⟩,.routed ⟨.exchange,.output,true⟩,
   .base .getEthToTokenInputPrice,.base .getEthToTokenOutputPrice,
   .base .getTokenToEthInputPrice,.base .getTokenToEthOutputPrice,
   .base .tokenAddress,.base .factoryAddress,.base .balanceOf,.base .transfer,
   .base .transferFrom,.base .approve,.base .allowance,.base .name,.base .symbol,
   .base .decimals,.base .totalSupply]

theorem members (x : Operation) : x ∈ all := by
  cases x with
  | base m => cases m <;> decide +kernel
  | liquidity b => cases b <;> decide +kernel
  | direct d e b => cases d <;> cases e <;> cases b <;> decide +kernel
  | routed k =>
    obtain ⟨m,e,b⟩ := k
    cases m <;> cases e <;> cases b <;> decide +kernel

theorem surface : (all.map endpoint).Perm program.endpoints := by decide +kernel
theorem canonical : all.map (fun x => x.endpoint.canonical) = signatures := by decide +kernel

private theorem align {α : Type} (f : α → Bucket.Method) (xs : List α) (ys : List Bucket.Method)
    (tags : xs.map (fun x => (f x).tag) = ys.map Bucket.Method.tag)
    (offsets : xs.map (fun x => (f x).pc) = ys.map Bucket.Method.pc) : xs.map f = ys := by
  induction xs generalizing ys with
  | nil => simpa using (List.map_eq_nil_iff.mp tags.symm).symm
  | cons x xs ih =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      simp only [List.map_cons,List.cons.injEq] at tags offsets ⊢
      refine ⟨?_,ih ys tags.2 offsets.2⟩
      have parts : ∀ a b : Bucket.Method, a.tag = b.tag → a.pc = b.pc → a = b := by
        rintro ⟨_,_⟩ ⟨_,_⟩ rfl rfl
        rfl
      exact parts _ _ tags.1 offsets.1

theorem table : all.map row = plan.methods := by
  apply align
  · have h := congrArg (List.map EVM.methodID) canonical
    rw [List.map_map,← Examples.ExchangeRouter.wired] at h
    exact h
  · decide +kernel

theorem listed (x : Operation) : x.endpoint ∈ program.endpoints :=
  surface.mem_iff.mp (List.mem_map.mpr ⟨x,members x,rfl⟩)

theorem known (x : Operation) : x.row ∈ plan.methods := by
  rw [← table]
  exact List.mem_map.mpr ⟨x,members x,rfl⟩

end Operation
end FormalEVM.Market
