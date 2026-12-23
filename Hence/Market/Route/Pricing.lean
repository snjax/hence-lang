import Hence.Market.Layout
import Hence.Market.Route.Limits

namespace Hence.Market.Route
open World World.Execution
open DSL.Exchange (price)
open DSL.Exchange.Full.Liquidity (Trace)
open DSL.Exchange.Full.Route (settle)
open DSL.Exchange.Full.Trade (priceThen)
open Liquidity (Live Model Origin)
open Peer (word)
set_option maxHeartbeats 1100000
set_option maxRecDepth 32000

variable {o : Origin} {tr : Trace} {p : Process} {k : Kind}
  {peer recipient : Address} {m : Bytes} {r n : Nat}

def computed (d : Snapshot) (k : Kind) (s : DSL.State) (tr : Trace) (peer : Address) (n r : Nat) : Model :=
  fun rs => priceThen s rs tr (settle (ambient d) s d.caller peer.val (k.order d.input) false rs tr n)
    (price k.exact r d.balance n)

theorem inputPath (d : Snapshot) (peer recipient : Address)
    (room : 32 ≤ m.length) (load : EVM.read 32 m = r) :
    ReadPath code d ⟨Layout.riReserve,[peer.val,recipient.val],m⟩ (10+5+16)
      ⟨1242,[r,d.balance,word d.input 4,Layout.riPrice,peer.val,recipient.val],m⟩ := by
  have a : ReadPath code d ⟨Layout.riReserve,[peer.val,recipient.val],m⟩ 10
      ⟨Layout.Path.preBalanceI.stop,[word d.input 4,Layout.riPrice,peer.val,recipient.val],m⟩ :=
    plain fun e s _ => Paths.preBalanceI _ _ _ _ _ _
  refine (a.trans (.selfbalance rfl (by simp))).trans ?_
  refine plain fun e s _ => ?_
  have path := Paths.priceInput d.input e s d.balance (word d.input 4) Layout.riPrice peer.val recipient.val m room
  rw [List.drop_zero,load] at path
  exact path

theorem outputPath (d : Snapshot) (n : Nat) (peer recipient : Address)
    (room : 32 ≤ m.length) (load : EVM.read 32 m = r) :
    ReadPath code d ⟨Layout.roReserve,[n,peer.val,recipient.val],m⟩ (7+5+24)
      ⟨if r = 0 then 63 else Layout.Path.priceOutput.start,[r,d.balance,n,Layout.roPrice,n,peer.val,recipient.val],m⟩ := by
  have a : ReadPath code d ⟨Layout.roReserve,[n,peer.val,recipient.val],m⟩ 7
      ⟨Layout.Path.preBalanceO.stop,[n,Layout.roPrice,n,peer.val,recipient.val],m⟩ :=
    plain fun e s _ => Paths.preBalanceO _ _ _ _ _ _ _
  refine (a.trans (.selfbalance rfl (by simp))).trans ?_
  refine plain fun e s _ => ?_
  have path := Paths.liquid d.input e s d.balance n Layout.roPrice n peer.val recipient.val m room
  rw [List.drop_zero,load] at path
  exact path

theorem priceInput (h : Live o p o.source)
    (cpu : p.cpu = ⟨Layout.riReserve,[peer.val,recipient.val],m⟩) (mem : m.length = 64)
    (load : EVM.read 32 m = r) (reserve : r < 2^256)
    (cash : (snapshot p).balance < 2^256) (positive : 0 < word (snapshot p).input 4)
    (side : k.exact = .input)
    (addr : (k.order (snapshot p).input).recipient.getD (snapshot p).caller = recipient.val) :
    Checks o p tr (computed (snapshot p) k o.source tr peer (word (snapshot p).input 4) r) := by
  have prepare := inputPath (snapshot p) peer recipient (by omega) load
  have path := Price.run .input (snapshot p).input m r (snapshot p).balance (word (snapshot p).input 4)
    Layout.riPrice [peer.val,recipient.val] reserve cash (word_fits _ _) (.inl positive)
    (by rw [destinations]; decide) (by simp)
  have both := prepare.trans (.pure path)
  unfold computed
  rw [side]
  cases result : price .input r (snapshot p).balance (word (snapshot p).input 4) with
  | failure =>
    rw [result] at both
    simp only [Price.landingAt] at both
    exact Checks.deny h cpu both (by simp) rfl
  | success v =>
    rw [result] at both
    refine Checks.follow h cpu both ?_
    exact minEther (peer:=peer) (recipient:=recipient) (eth:=v) (h.step _ _) rfl mem side addr

theorem priceOutput (h : Live o p o.source)
    (cpu : p.cpu = ⟨Layout.roReserve,[n,peer.val,recipient.val],m⟩) (mem : m.length = 64)
    (load : EVM.read 32 m = r) (reserve : r < 2^256)
    (cash : (snapshot p).balance < 2^256) (fit : n < 2^256)
    (side : k.exact = .output)
    (addr : (k.order (snapshot p).input).recipient.getD (snapshot p).caller = recipient.val) :
    Checks o p tr (computed (snapshot p) k o.source tr peer n r) := by
  have prepare := outputPath (snapshot p) n peer recipient (by omega) load
  unfold computed
  rw [side]
  by_cases empty : r = 0
  · rw [ite_eq_left empty] at prepare
    refine Checks.deny h cpu prepare (by simp) ?_
    simp only [price,empty,Nat.lt_irrefl,false_and,↓reduceIte]; rfl
  rw [ite_eq_right empty] at prepare
  have jump : ReadPath code (snapshot p)
      ⟨Layout.Path.priceOutput.start,[r,(snapshot p).balance,n,Layout.roPrice,n,peer.val,recipient.val],m⟩ 11
      ⟨1284,[r,(snapshot p).balance,n,Layout.roPrice,n,peer.val,recipient.val],m⟩ :=
    plain fun e s _ => Paths.priceOutput _ _ _ _ _ _ _ _ _ _ _
  have path := Price.run .output (snapshot p).input m r (snapshot p).balance n
    Layout.roPrice [n,peer.val,recipient.val] reserve cash fit (.inr ⟨rfl,Nat.pos_of_ne_zero empty⟩)
    (by rw [destinations]; decide) (by simp)
  have both := (prepare.trans jump).trans (.pure path)
  cases result : price .output r (snapshot p).balance n with
  | failure =>
    rw [result] at both
    simp only [Price.landingAt] at both
    exact Checks.deny h cpu both (by simp) rfl
  | success v =>
    rw [result] at both
    refine Checks.follow h cpu both ?_
    exact maxima (peer:=peer) (recipient:=recipient) (n:=n) (v:=v) (h.step _ _) rfl mem side addr

end Hence.Market.Route
