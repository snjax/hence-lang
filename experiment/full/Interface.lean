import ir.Pair
import ir.Deploy

namespace Proof.V1
open AMM AMM.V1
open Dispatch.uniswap
set_option maxHeartbeats 3000000
set_option maxRecDepth 30000

inductive Action where
  | setup | mint | burn
  | buy (gift out : Bool)
  | sell (gift out : Bool)
  | route (factory gift out : Bool)
  | quote (reverse out : Bool)
  | token | factory | balance | send | delegated | approve | limit
  | name | symbol | decimals | supply

def Action.entry : Action → ABI.Entry
  | .setup => ABI.V1.setup
  | .mint => ABI.V1.addLiquidity
  | .burn => ABI.V1.removeLiquidity
  | .buy g o => Direct.buyMethod g o
  | .sell g o => Direct.sellMethod g o
  | .route f g o => IR.V1.routeMethod f g o
  | .quote r o => quoteABI r o
  | .token => ABI.V1.tokenAddress
  | .factory => ABI.V1.factoryAddress
  | .balance => ABI.V1.balanceOf
  | .send => ABI.V1.transfer
  | .delegated => ABI.V1.transferFrom
  | .approve => ABI.V1.approve
  | .limit => ABI.V1.allowance
  | .name => ABI.V1.name
  | .symbol => ABI.V1.symbol
  | .decimals => ABI.V1.decimals
  | .supply => ABI.V1.totalSupply

def table : List Action := [
  .setup,.mint,.burn,
  .buy false false,.buy true false,.buy false true,.buy true true,
  .sell false false,.sell true false,.sell false true,.sell true true,
  .route true false false,.route true true false,.route true false true,.route true true true,
  .route false false false,.route false true false,.route false false true,.route false true true,
  .quote false false,.quote false true,.quote true false,.quote true true,
  .token,.factory,.balance,.send,.delegated,.approve,.limit,.name,.symbol,.decimals,.supply]

deriving instance DecidableEq for ABI.Entry

def row (a : Action) : Option Dispatch.Method :=
  match (api.methods.zip plan.ms).find? (fun i => i.1.1.signature == a.entry.signature) with
  | none => none
  | some ((b,_),k) => if b = a.entry then some k else none

theorem exhaustive : table.map row = plan.ms.map some := by rfl

def matched (d : Dispatch.Input) (a : Action) :=
  match row a with
  | some k => d.sig == k.sel && Dispatch.valid d k
  | none => false

theorem selectedRow (d : Dispatch.Input) {a : Action} (h : matched d a) : accepts a.entry d := by
  unfold matched at h
  split at h
  next k hit =>
    unfold row at hit
    split at hit
    · contradiction
    next b args j eq =>
      split at hit
      next same =>
        subst b
        cases hit
        exact ⟨args,k,eq,by simpa using h⟩
      · contradiction
  · contradiction

theorem missed (d : Dispatch.Input) (h : table.find? (matched d) = none) :
    ∀ k ∈ plan.ms, d.sig ≠ k.sel ∨ Dispatch.valid d k = false := by
  intro k hk
  have hit := List.mem_map_of_mem (f := some) hk
  rw [← exhaustive] at hit
  obtain ⟨a,mem,eq⟩ := List.mem_map.mp hit
  have neg := List.find?_eq_none.mp h a mem
  by_cases sel : d.sig = k.sel
  · right
    simpa [matched,eq,sel] using neg
  · exact .inl sel

-- This table denotes complete external behaviour, including the visible
-- storage and the entire continuation for each possible external reply.
def effect (e : Frame) (s : Store) : Action → Result
  | .name => .ok s [s 0] []
  | .symbol => .ok s [s 1] []
  | .decimals => .ok s [s 2] []
  | .supply => .ok s [s 3] []
  | .token => .ok s [s 6] []
  | .factory => .ok s [s 7] []
  | .balance => reject (e.d.load 4 >>> 160) (.ok s [s (balanceSlot e (e.d.load 4))] [])
  | .limit => reject (e.d.load 36 >>> 160) (reject (e.d.load 4 >>> 160)
      (.ok s [s (limitSlot e (e.d.load 4) (e.d.load 36))] []))
  | .setup => reject (e.d.load 4 >>> 160) (reject e.d.value (reject (Dispatch.flag (e.d.load 4 = 0))
      (reject (s 6 ||| s 7) (write e (.ok (setupState e s) [] [])))))
  | .approve => reject (e.d.load 4 >>> 160) (write e
      (.ok (put s (limitSlot e e.caller (e.d.load 4)) (e.d.load 36)) [1]
        [⟨[approvalTopic,e.caller,e.d.load 4],[e.d.load 36]⟩]))
  | .send => reject (e.d.load 4 >>> 160)
      (move e s e.caller (e.d.load 4) (e.d.load 36) fun t ev => .ok t [1] [ev])
  | .delegated => reject (e.d.load 4 >>> 160) (reject (e.d.load 36 >>> 160)
      (move e s (e.d.load 4) (e.d.load 36) (e.d.load 68) (spend e (e.d.load 4) (e.d.load 68))))
  | .quote r o => quote e s (if o then priceOut else priceIn) r
  | .buy g o =>
      let f := if o then buyExact e s else fun dst => buy e s dst (e.d.load 4) false
      if g then destination e 68 f else f e.caller
  | .sell g o =>
      let f := fun dst => sell e s dst o
      if g then destination e 100 f else f e.caller
  | .route f g o => routed e s f g o
  | .mint => mint e s
  | .burn => burn e s

def reaction (e : Frame) (s : Store) :=
  if e.d.size = 0 then buy e s e.caller 1 true
  else match table.find? (matched e.d) with
  | some a => effect e s a
  | none => .revert

theorem handler (e : Frame) (s m : Store) (a : Action) (h : accepts a.entry e.d) :
    IR.V1.invoke e s m = effect e s a := by
  rw [IR.V1.callBound]
  cases a with
  | setup => rw [pc0_setup e s m h]; cases hs : e.static <;> simp [effect,write,hs]
  | approve => rw [pc0_approve e s m h]; cases hs : e.static <;> simp [effect,write,hs]
  | mint => exact pc0_addLiquidity e s m h
  | burn => exact pc0_removeLiquidity e s m h
  | name => exact pc0_name e s m h
  | symbol => exact pc0_symbol e s m h
  | decimals => exact pc0_decimals e s m h
  | supply => exact pc0_totalSupply e s m h
  | token => exact pc0_tokenAddress e s m h
  | factory => exact pc0_factoryAddress e s m h
  | balance => exact pc0_balanceOf e s m h
  | limit => exact pc0_allowance e s m h
  | send => exact pc0_transfer e s m h
  | delegated => exact pc0_transferFrom e s m h
  | quote r o =>
    cases r <;> cases o
    · exact pc0_getEthToTokenInputPrice e s m h
    · exact pc0_getEthToTokenOutputPrice e s m h
    · exact pc0_getTokenToEthInputPrice e s m h
    · exact pc0_getTokenToEthOutputPrice e s m h
  | buy g o =>
    cases g <;> cases o
    · exact pc0_ethToTokenSwapInput e s m h
    · exact pc0_ethToTokenSwapOutput e s m h
    · exact pc0_ethToTokenTransferInput e s m h
    · exact pc0_ethToTokenTransferOutput e s m h
  | sell g o =>
    cases g <;> cases o
    · exact pc0_tokenToEthSwapInput e s m h
    · exact pc0_tokenToEthSwapOutput e s m h
    · exact pc0_tokenToEthTransferInput e s m h
    · exact pc0_tokenToEthTransferOutput e s m h
  | route f g o =>
    rw [← IR.V1.callBound]
    exact IR.V1.routedAt e s m f g o h

theorem allInputs (e : Frame) (s m : Store) :
    IR.V1.invoke e s m = reaction e s := by
  unfold reaction
  split
  next zero => rw [IR.V1.callBound,pc0_receive e s m zero]
  next nz =>
    split
    next a h => exact handler e s m a (selectedRow _ (List.find?_some h))
    next h => exact IR.V1.unknown e s m (missed _ h) (.inr nz)
end Proof.V1
