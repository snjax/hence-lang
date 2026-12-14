import full.History
namespace Proof.V1
open AMM AMM.V1 IR.V1
open UniswapV1 (Holder)
open Dispatch (M)
set_option maxHeartbeats 4000000
set_option maxRecDepth 30000

-- The hypotheses of each rule are local to its observation. Every handler
-- additionally specifies the complete call tree, even when they do not hold.
variable (e : Frame) (s : Store) (r : Result)

def ruleBuyIn (gift empty : Bool) : Prop :=
  ∀ (x : Nat) (_word : e.eth < M) (_credit : e.eth = x + e.d.value),
    gatePrice (buyGate e s gift empty) false e.d.value x (reserve e s) (s 3)
      (receiveTokens e s (Direct.target e gift 68) (if empty then 1 else e.d.load 4) empty)
      r

def ruleBuyOut (gift : Bool) : Prop :=
  ∀ (x : Nat) (_word : e.eth < M) (_credit : e.eth = x+e.d.value) (_wy : reserve e s < M),
    gatePrice (buyGate e s gift false) true (e.d.load 4) x (reserve e s) (s 3)
      (buyFinish e s (Direct.target e gift 68)) r

def ruleSellTrade (gift out : Bool) : Prop :=
  ∀ (_word : e.eth < M),
    gatePrice (sellGate e s gift) out (e.d.load 4) (reserve e s) e.eth (s 3)
      (sellFinish e s (Direct.target e gift 100) out) r

def ruleAllRoutes (factory gift out : Bool) : Prop :=
  ∀ (_word : e.eth < M),
    let pool := poolAt e s factory gift
    let amount := amountAt e s pool out
    (IR.V1.ready e s factory gift out ∧ PriceRule out amount (reserve e s) e.eth (s 3)
        (continueRoute e s pool (Direct.target e gift 132) out amount) r) ∨
    (¬ IR.V1.ready e s factory gift out ∧ r = .revert)

def ruleAllQuotes (rev out : Bool) : Prop :=
  ∀ (_ethWord : e.eth < M) (_balanceWord : (e.balanceOf (s 6) e.self s).2 < M),
    let b := (e.balanceOf (s 6) e.self s).2
    let x := if rev then b else e.eth
    let y := if rev then e.eth else b
    let a := e.d.load 4
    if AMM.V1.ready e s && fitsPrice out a x y then
      ∃ q, r = .ok s [q] [] ∧ relationAt out a x y (s 3) q
    else r = .revert

def ruleDeposits : Prop :=
  ∀ (x y : Nat)
    (_env : IR.V1.Environment e s y)
    (_value : e.eth = x+e.d.value)
    (_word : e.eth < M)
    (_limit : e.d.load 36 < M)
    (_bal : s (balanceSlot e e.caller) < M)
    (_total : s 3 < M),
    (allowed e s x y ∧ ∃ t tokens n, IR.V1.drive e (s 6) 2 e.eth y r = some t ∧ issued e s x y tokens n t) ∨
    (¬ allowed e s x y ∧ r = .revert)

def ruleWithdrawals : Prop :=
  ∀ (y : Nat)
    (_env : IR.V1.Environment e s y)
    (_bal : s (balanceSlot e e.caller) < M)
    (_total : s 3 < M),
    (canBurn e s y ∧ ∃ t v tokens, IR.V1.drive e (s 6) 2 e.eth y r = some t ∧
      UniswapV1.redeem (market e.eth y (s 3)) (e.d.load 4) v tokens ∧
      Protocol.Equations (UniswapV1.burn v tokens (e.d.load 4)) (market e.eth y (s 3)) t.state ∧
      t.ret = [v,tokens] ∧ t.store (balanceSlot e e.caller)+e.d.load 4 = s (balanceSlot e e.caller)) ∨
    (¬ canBurn e s y ∧ r = .revert)

def ruleLpTransfer : Prop :=
  ∀ (a b : Holder)
    (n : Nat)
    (_caller : e.caller = a.owner.val)
    (_destination : e.d.load 4 = b.owner.val)
    (_amount : e.d.load 36 = n)
    (_keys : Function.Injective (index e))
    (_live : e.static = false)
    (_word : ledger e s a < M)
    (_funded : n ≤ ledger e s a)
    (_fit : a ≠ b → ledger e s b + n < M),
    ∃ t, r = .ok t [1] [⟨[transferTopic,a.owner.val,b.owner.val],[n]⟩] ∧
      Protocol.Equations (UniswapV1.transfer a b n) (ledger e s) (ledger e t)

def ruleLpApprove : Prop :=
  ∀ (a c : Holder)
    (n : Nat)
    (_caller : e.caller = a.owner.val)
    (_spender : e.d.load 4 = c.owner.val)
    (_amount : e.d.load 36 = n)
    (keys : Layout e)
    (_tracked : keys.seen (a,c))
    (_live : e.static = false),
    ∃ t, r = .ok t [1] [⟨[approvalTopic,a.owner.val,c.owner.val],[n]⟩] ∧
      ledger e t = ledger e s ∧
      observes keys (UniswapV1.approve a c n) s t

def ruleLpDelegated : Prop :=
  ∀ (a b c : Holder)
    (n : Nat)
    (_caller : e.caller = c.owner.val)
    (_source : e.d.load 4 = a.owner.val)
    (_destination : e.d.load 36 = b.owner.val)
    (_amount : e.d.load 68 = n)
    (keys : Layout e)
    (_tracked : keys.seen (a,c))
    (_live : e.static = false)
    (_word : ledger e s a < M)
    (_funded : n ≤ ledger e s a)
    (_fit : a ≠ b → ledger e s b + n < M)
    (_bound : limits e s (a,c) < M)
    (_permitted : n ≤ limits e s (a,c)),
    ∃ t, r = .ok t [1] [⟨[transferTopic,a.owner.val,b.owner.val],[n]⟩] ∧
      Protocol.Equations (UniswapV1.transfer a b n) (ledger e s) (ledger e t) ∧
      observes keys (UniswapV1.spend a c n) s t

def ruleInsufficientLimit : Prop :=
  ∀ (a b c : Holder)
    (n : Nat)
    (_caller : e.caller = c.owner.val)
    (_source : e.d.load 4 = a.owner.val)
    (_destination : e.d.load 36 = b.owner.val)
    (_amount : e.d.load 68 = n)
    (keys : Layout e)
    (_tracked : keys.seen (a,c))
    (_live : e.static = false)
    (_word : ledger e s a < M)
    (_funded : n ≤ ledger e s a)
    (_fit : a ≠ b → ledger e s b + n < M)
    (_short : limits e s (a,c) < n),
    r = .revert

def obligation : Action → Prop
  | .buy g false => ruleBuyIn e s r g false
  | .buy g true => ruleBuyOut e s r g
  | .sell g o => ruleSellTrade e s r g o
  | .route f g o => ruleAllRoutes e s r f g o
  | .quote rev o => ruleAllQuotes e s r rev o
  | .mint => ruleDeposits e s r
  | .burn => ruleWithdrawals e s r
  | .send => ruleLpTransfer e s r
  | .approve => ruleLpApprove e s r
  | .delegated => ruleLpDelegated e s r ∧ ruleInsufficientLimit e s r
  | a => r = effect e s a

theorem actionRule (m : Store) (a : Action) (h : accepts a.entry e.d) :
    obligation e s (invoke e s m) a := by
  cases a with
  | buy g o =>
    cases o
    · exact fun x => buyIn e s m g false x h
    · exact fun x => buyOut e s m g x h
  | sell g o => exact sellTrade e s m g o h
  | route f g o => exact fun w => allRoutes e s m f g o w h
  | quote rev o =>
    rw [callBound]
    exact allQuotes e s m rev o h
  | mint => exact fun x y env => deposits e s m x y env h
  | burn => exact fun y env => withdrawals e s m y env h
  | send =>
    rw [callBound]
    exact fun a b n => lpTransfer e s m a b n h
  | approve =>
    rw [callBound]
    exact fun a c n => lpApprove e s m a c n h
  | delegated =>
    rw [callBound]
    exact ⟨fun a b c n => lpDelegated e s m a b c n h,
      fun a b c n => insufficientLimit e s m a b c n h⟩
  | _ => exact handler e s m _ h

def protocol :=
  Complete r ∧ r = reaction e s ∧
  (e.d.size = 0 → ruleBuyIn e s r false true) ∧
  (∀ a : Action, accepts a.entry e.d → obligation e s r a) ∧
  (e.d.size ≠ 0 → (∀ a ∈ table, matched e.d a = false) → r = .revert)

theorem protocolAtPC0 (m : Store) : protocol e s (invoke e s m) := by
  refine ⟨noHoles _ _ _,allInputs _ _ _,?_,actionRule e s m,?_⟩
  · exact fun empty x => buyIn e s m false true x ⟨rfl,empty⟩
  · intro nz bad
    apply IR.V1.unknown _ _ _ _ (.inr nz)
    apply missed
    exact List.find?_eq_none.mpr fun a ha => by simp [bad a ha]

theorem everyPoolEntry (env : Environment) (mem : Frame → Store) (w : World) (c : Message)
    (localPool : env.pool c.target) :
    protocol (localFrame env w c) (w.stores c.target) (beginCall env (compiled mem) w c) := by
  simp only [beginCall,localPool,↓reduceIte,compiled]
  exact protocolAtPC0 _ _ _
end Proof.V1
