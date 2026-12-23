import Hence.Market.Layout
import Hence.Market.Route.Exact.Limits
import Hence.Market.Route.Pricing

namespace Hence.Market.Route.Costed
open World World.Execution
open DSL.Exchange (price)
open Market.Exact (low)
open Liquidity (Live Origin)
open Peer (word)
set_option maxHeartbeats 850000
set_option maxRecDepth 32000

variable {o : Origin} {p : Process} {m : Bytes} {asset peer recipient : Address}
    {r n : Nat}

def inputPrice (j : State) (p : Process) (asset peer recipient : Address) (r : Nat) :=
  let a := price .input r (snapshot p).balance (word (snapshot p).input 4)
  let gas := 31 + Price.cost .input a
  match a with
  | .failure _ => Gate.rejected j p (gas+5)
  | .success v =>
    low j p gas (minimum j (Gate.back p Layout.riPrice [v,peer.val,recipient.val] gas) asset peer recipient v)

theorem inputPrice_eq (h : Live o p o.source) (token : DSL.Exchange.token o.source = asset.val)
    (cpu : p.cpu = ⟨Layout.riReserve,[peer.val,recipient.val],m⟩) (mem : m.length = 64)
    (load : EVM.read 32 m = r) (reserve : r < 2^256)
    (cash : (snapshot p).balance < 2^256) (positive : 0 < word (snapshot p).input 4)
    (j : State) : eval j p = inputPrice j p asset peer recipient r := by
  have prepare := inputPath (snapshot p) peer recipient (by omega) load
  have path := Price.run .input (snapshot p).input m r (snapshot p).balance (word (snapshot p).input 4)
    Layout.riPrice [peer.val,recipient.val] reserve cash (word_fits _ _) (.inl positive)
    (by rw [destinations]; decide) (by simp)
  have both := prepare.trans (.pure path)
  unfold inputPrice
  dsimp only
  cases result : price .input r (snapshot p).balance (word (snapshot p).input 4) with
  | failure =>
    rw [result] at both
    simp only [Price.landingAt] at both
    exact reject h cpu both (by simp) j
  | success v =>
    rw [result] at both
    have eq := Market.Exact.adv (both p h.img rfl cpu)
      (minimum_eq (peer:=peer) (recipient:=recipient) (eth:=v) (h.step _ _) token rfl mem j)
    unfold Gate.back
    rw [cpu]
    exact eq

def outputPrice (j : State) (p : Process) (asset peer recipient : Address) (r n : Nat) :=
  if r = 0 then Gate.rejected j p (36+5) else
  let a := price .output r (snapshot p).balance n
  let gas := 47 + Price.cost .output a
  match a with
  | .failure _ => Gate.rejected j p (gas+5)
  | .success v =>
    low j p gas (maximum j (Gate.back p Layout.roPrice [v,n,peer.val,recipient.val] gas) asset peer recipient v n)

theorem outputPrice_eq (h : Live o p o.source) (token : DSL.Exchange.token o.source = asset.val)
    (cpu : p.cpu = ⟨Layout.roReserve,[n,peer.val,recipient.val],m⟩) (mem : m.length = 64)
    (load : EVM.read 32 m = r) (reserve : r < 2^256)
    (cash : (snapshot p).balance < 2^256) (fit : n < 2^256)
    (j : State) : eval j p = outputPrice j p asset peer recipient r n := by
  have prepare := outputPath (snapshot p) n peer recipient (by omega) load
  unfold outputPrice
  by_cases empty : r = 0
  · rw [ite_eq_left empty] at prepare ⊢
    exact reject h cpu prepare (by simp) j
  rw [ite_eq_right empty] at prepare ⊢
  have jump : ReadPath code (snapshot p)
      ⟨Layout.Path.priceOutput.start,[r,(snapshot p).balance,n,Layout.roPrice,n,peer.val,recipient.val],m⟩ 11
      ⟨1284,[r,(snapshot p).balance,n,Layout.roPrice,n,peer.val,recipient.val],m⟩ :=
    plain fun e s _ => Paths.priceOutput _ _ _ _ _ _ _ _ _ _ _
  have path := Price.run .output (snapshot p).input m r (snapshot p).balance n
    Layout.roPrice [n,peer.val,recipient.val] reserve cash fit (.inr ⟨rfl,Nat.pos_of_ne_zero empty⟩)
    (by rw [destinations]; decide) (by simp)
  have both := (prepare.trans jump).trans (.pure path)
  dsimp only
  cases result : price .output r (snapshot p).balance n with
  | failure =>
    rw [result] at both
    simp only [Price.landingAt] at both
    exact reject h cpu both (by simp) j
  | success v =>
    rw [result] at both
    have eq := Market.Exact.adv (both p h.img rfl cpu)
      (maximum_eq (peer:=peer) (recipient:=recipient) (eth:=n) (n:=v) (h.step _ _) token rfl mem j)
    unfold Gate.back
    rw [cpu]
    exact eq

end Hence.Market.Route.Costed
