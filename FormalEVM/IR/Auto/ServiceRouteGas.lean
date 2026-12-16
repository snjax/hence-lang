import FormalEVM.IR.Auto.ServiceStaticGas

/-! Backward gas analysis of the two routed price paths. The cost of the
    continuation is supplied by the caller. Conditions on its observations
    are passed only through branches which reach it. -/
namespace FormalEVM.IR.Auto.ServiceRouteGas
open EVM World.Execution ServiceSwapGas
open World hiding Bytes
open DSL.Exchange (Exact)
open ServicePriceInputs (withPrice)
open ServiceQuotes (ChildBudget)
set_option maxRecDepth 16000
set_option maxHeartbeats 650000

variable {P : Option Outcome → Prop} {c : Limits} {j : State} {p : Process}
  {t peer to : Address} {reject exit query pc fee n r tail gas : Nat}
  {xs : List Nat} {e : Exact} {ends : ServiceRoutes.Settlements}
  {k : ServiceRoutePrice.Continue} {b : ChildBudget}

def priceCost (fee reject exit : Nat) (e : Exact) (tail : Nat) :=
  withPrice fee reject exit e (.success 0) + tail

theorem priced {cont : StaticWord.Continuation}
    (follow : ∀ q x, P (cont q x) → Funded c t q tail (cont q x)) :
    let result := ServiceRoutePrice.priced j fee reject exit pc xs e n cont p r
    P result → Funded c t p (priceCost fee reject exit e tail) result := by
  unfold ServiceRoutePrice.priced priceCost
  dsimp only
  cases DSL.Exchange.price e r (snapshot p).balance n with
  | failure err =>
    intro _
    refine denied ?_
    simp only [withPrice, Exchange.Price.fee]
    omega
  | success x =>
    exact ServicePeerGas.underTimed (q:=World.Execution.next p
      (withPrice fee reject exit e (.success x)) ⟨pc,x::xs,p.cpu.memory⟩ p.journal)
        (follow _ x) rfl rfl rfl

def inputCost (c : Limits) (reject exit tail : Nat) :=
  17 + queryCost c (priceCost 31 reject exit .input tail)

theorem input (follow : ∀ q x y, P (k q x y) → Funded c t q tail (k q x y)) :
    let result := ServiceRoutePrice.input j p query reject exit ends t peer to k
    P result → Funded c t p (inputCost c reject exit tail) result := by
  unfold ServiceRoutePrice.input inputCost
  dsimp only
  refine ServicePeerGas.underTimed (q:=World.Execution.next p 17
    ⟨query,[peer.val,(ends .input).reserve,to.val],p.cpu.memory⟩ p.journal) ?_ rfl rfl rfl
  unfold ServiceRoutePrice.reserve
  refine underQuery ?_
  intro q
  exact priced (fun a x => follow a x _)

def fromPeerCost (c : Limits) (reject exit tail : Nat) :=
  22 + queryCost c (max 41 (priceCost 47 reject exit .output tail))

theorem fromPeer (follow : ∀ q x y, P (k q x y) → Funded c t q tail (k q x y)) :
    let result := ServiceRoutePrice.fromPeer j query reject exit ends t peer to k p n
    P result → Funded c t p (fromPeerCost c reject exit tail) result := by
  unfold ServiceRoutePrice.fromPeer fromPeerCost
  dsimp only
  refine ServicePeerGas.underTimed (q:=ServicePeerQuote.atQuery p query
    (ends .output).reserve n [peer.val,to.val]) ?_ rfl rfl rfl
  unfold ServiceRoutePrice.reserve
  refine underQuery ?_
  intro q
  dsimp only
  split
  · exact fun _ => denied (Nat.le_max_left ..)
  intro ok
  refine Funded.weaken ?_ (Nat.le_max_right ..)
  exact priced (fun a x => follow a x n) ok

def outputCost (c : Limits) (b : ChildBudget) (reject exit tail : Nat) :=
  ServiceStaticGas.outputBudget b (fromPeerCost c reject exit tail)

theorem output (known : c.bounded → b.isSome)
    (follow : ∀ q x y, P (k q x y) → Funded c t q tail (k q x y)) :
    let result := ServiceRoutePrice.output j p query reject exit gas ends t peer to k
    P result → ServiceStaticGas.Metered b peer result →
      Funded c t p (outputCost c b reject exit tail) result :=
  ServiceStaticGas.underOutput known (fun _ _ => fromPeer follow)

end FormalEVM.IR.Auto.ServiceRouteGas
