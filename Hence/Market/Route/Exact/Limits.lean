import Hence.Market.Layout
import Hence.Market.Route.Exact.Pay
import Hence.Market.Route.Limits

namespace Hence.Market.Route.Costed
open World World.Execution
open Liquidity (Live Origin)
open Market.Exact (low)
open Peer (word)
set_option maxHeartbeats 750000
set_option maxRecDepth 30000

variable {o : Origin} {p : Process} {m : Bytes} {asset peer recipient : Address}
    {n eth : Nat} {f : EVM.Frame} {xs : List Nat} {g : Nat}

theorem reject (h : Live o p o.source) (cpu : p.cpu = f)
    (path : ReadPath code (snapshot p) f g ⟨63,xs,m⟩) (room : xs.length ≤ 1022) (j : State) :
    eval j p = Gate.rejected j p (g+5) := by
  let q := next p g ⟨63,xs,m⟩ p.journal
  have deny : Gate.Deny (image q) 63 := by rw [show image q = code from h.img]; exact Guards.deny
  exact deny.linear (path p h.img rfl cpu) rfl room j

def minimum (j : State) (p : Process) (asset peer recipient : Address) (eth : Nat) :=
  let i := Pure.input p.env
  let n := word i 4
  if word i 68 > eth then Gate.rejected j p (26+5) else
    let q := next p (26+20) (collectFrame .input n eth peer recipient p.cpu.memory) p.journal
    low j p (26+20) (collect j q asset .input n eth peer recipient)

theorem minimum_eq (h : Live o p o.source) (token : DSL.Exchange.token o.source = asset.val)
    (cpu : p.cpu = ⟨Layout.riPrice,[eth,peer.val,recipient.val],m⟩) (mem : m.length = 64) (j : State) :
    eval j p = minimum j p asset peer recipient eth := by
  let i := (snapshot p).input
  have path : ReadPath code (snapshot p) ⟨Layout.riPrice,[eth,peer.val,recipient.val],m⟩ 26
      ⟨if word i 68 > eth then 63 else Layout.Path.collectI.start,[eth,peer.val,recipient.val],m⟩ :=
    plain fun e s _ => Paths.minEther i e s eth peer.val recipient.val m
  unfold minimum
  dsimp only
  split
  next bad =>
    rw [ite_eq_left (show word i 68 > eth from bad)] at path
    exact reject h cpu path (by simp) j
  next good =>
    rw [ite_eq_right (show ¬ word i 68 > eth from good)] at path
    have buy : ReadPath code (snapshot p) ⟨Layout.Path.collectI.start,[eth,peer.val,recipient.val],m⟩ 20
        ⟨1395,[word i 4,Layout.riCollected,eth,peer.val,recipient.val],m⟩ :=
      plain fun e s _ => Paths.collectI i e s eth peer.val recipient.val m
    rw [cpu]
    exact Market.Exact.adv ((path.trans buy) p h.img rfl cpu)
      (collect_eq (mode:=.input) (n:=word i 4) (eth:=eth) (peer:=peer) (recipient:=recipient)
        (h.step _ _) token rfl mem (word_fits _ _) j)

def maximum (j : State) (p : Process) (asset peer recipient : Address) (n eth : Nat) :=
  let i := Pure.input p.env
  if eth ≤ word i 68 ∧ n ≤ word i 36 then
    let q := next p (41+17) (collectFrame (.output n) n eth peer recipient p.cpu.memory) p.journal
    low j p (41+17) (collect j q asset (.output n) n eth peer recipient)
  else Gate.rejected j p (41+5)

private theorem within (n eth x y : Nat) :
    EVM.flag (x < n) ||| EVM.flag (y < eth) = 0 ↔ n ≤ x ∧ eth ≤ y := by
  unfold EVM.flag
  split <;> split <;> simp <;> omega

theorem maximum_eq (h : Live o p o.source) (token : DSL.Exchange.token o.source = asset.val)
    (cpu : p.cpu = ⟨Layout.roPrice,[n,eth,peer.val,recipient.val],m⟩) (mem : m.length = 64) (j : State) :
    eval j p = maximum j p asset peer recipient n eth := by
  let i := Pure.input p.env
  have path : ReadPath code (snapshot p) ⟨Layout.roPrice,[n,eth,peer.val,recipient.val],m⟩ 41
      ⟨if eth ≤ word i 68 ∧ n ≤ word i 36 then Layout.Path.collectO.start else 63,[n,eth,peer.val,recipient.val],m⟩ := by
    apply plain
    intro e s _
    have check := Paths.maxima i e s n eth peer.val recipient.val m
    simp only [within] at check
    exact check
  unfold maximum
  dsimp only
  split
  next ok =>
    rw [ite_eq_left (show eth ≤ word i 68 ∧ n ≤ word i 36 from ok)] at path
    have buy : ReadPath code (snapshot p) ⟨Layout.Path.collectO.start,[n,eth,peer.val,recipient.val],m⟩ 17
        ⟨1395,[n,Layout.roCollected,n,eth,peer.val,recipient.val],m⟩ :=
      plain fun e s _ => Paths.collectO i e s n eth peer.val recipient.val m
    rw [cpu]
    exact Market.Exact.adv ((path.trans buy) p h.img rfl cpu)
      (collect_eq (mode:=.output n) (n:=n) (eth:=eth) (peer:=peer) (recipient:=recipient)
        (h.step _ _) token rfl mem (Nat.lt_of_le_of_lt ok.2 (word_fits i 36)) j)
  next bad =>
    rw [ite_eq_right (show ¬ (eth ≤ word i 68 ∧ n ≤ word i 36) from bad)] at path
    exact reject h cpu path (by simp) j

end Hence.Market.Route.Costed
