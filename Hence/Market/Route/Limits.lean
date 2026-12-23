import Hence.Market.Layout
import Hence.Market.Route.Collect
import Hence.Market.Price

namespace Hence.Market.Route
open World World.Execution
open DSL.Exchange.Full.Liquidity (Trace stop)
open DSL.Exchange.Full.Route (settle)
open Liquidity (Live Model Origin)
open Peer (word)
set_option maxHeartbeats 800000
set_option maxRecDepth 30000

variable {o : Origin} {tr : Trace} {p : Process} {f b : EVM.Frame} {g : Nat}
  {m : Bytes} {xs : List Nat} {model : Model} {peer recipient : Address}
  {k : Kind} {n eth v : Nat}

theorem Checks.deny (h : Live o p o.source)
    (cpu : p.cpu = f) (path : ReadPath code (snapshot p) f g ⟨63,xs,m⟩)
    (room : xs.length ≤ 1022)
    (stop : model [] = some (⟨.failure .empty,tr⟩,o.source)) :
    Checks o p tr model := by
  let q := next p g ⟨63,xs,m⟩ p.journal
  have deny : Gate.Deny (image q) 63 := by rw [show image q = code from h.img]; exact Guards.deny
  unfold Checks
  rw [deny.linear (path p h.img rfl cpu) rfl room]
  exact .rejected stop

theorem Checks.follow (h : Live o p o.source)
    (cpu : p.cpu = f) (path : ReadPath code (snapshot p) f g b)
    (tail : Checks o (next p g b p.journal) tr model) : Checks o p tr model :=
  Checks.advance (path p h.img rfl cpu) rfl tail

def limit (d : Snapshot) (k : Kind) (s : DSL.State) (tr : Trace) (peer : Address) (n v : Nat) : Model :=
  fun rs => settle (ambient d) s d.caller peer.val (k.order d.input) false rs tr n v

theorem minEther (h : Live o p o.source)
    (cpu : p.cpu = ⟨Layout.riPrice,[eth,peer.val,recipient.val],m⟩) (mem : m.length = 64)
    (side : k.exact = .input)
    (addr : (k.order (snapshot p).input).recipient.getD (snapshot p).caller = recipient.val) :
    Checks o p tr (limit (snapshot p) k o.source tr peer (word (snapshot p).input 4) eth) := by
  let i := (snapshot p).input
  have path : ReadPath code (snapshot p) ⟨Layout.riPrice,[eth,peer.val,recipient.val],m⟩ 26
      ⟨if word i 68 > eth then 63 else Layout.Path.collectI.start,[eth,peer.val,recipient.val],m⟩ :=
    plain fun e s _ => Paths.minEther i e s eth peer.val recipient.val m
  have e : (k.order (snapshot p).input).exact = .input := side
  by_cases bad : word i 68 > eth
  · rw [ite_eq_left bad] at path
    refine Checks.deny h cpu path (by simp) ?_
    have off : ¬ (k.order (snapshot p).input).etherLimit ≤ eth := Nat.not_le.mpr bad
    simp only [limit,settle,e,off,↓reduceIte]; rfl
  rw [ite_eq_right bad] at path
  have ok : (k.order (snapshot p).input).etherLimit ≤ eth := Nat.le_of_not_gt bad
  have buy : ReadPath code (snapshot p) ⟨Layout.Path.collectI.start,[eth,peer.val,recipient.val],m⟩ 20
      ⟨1395,[word i 4,Layout.riCollected,eth,peer.val,recipient.val],m⟩ :=
    plain fun e s _ => Paths.collectI i e s eth peer.val recipient.val m
  refine Checks.follow h cpu (path.trans buy) ?_
  unfold limit; simp only [settle,e,addr,ok,↓reduceIte]
  exact collectInput (peer:=peer) (recipient:=recipient) (eth:=eth) (h.step _ _) rfl mem

private theorem within (n eth x y : Nat) :
    EVM.flag (x < n) ||| EVM.flag (y < eth) = 0 ↔ n ≤ x ∧ eth ≤ y := by
  unfold EVM.flag
  split <;> split <;> simp <;> omega

theorem maxima (h : Live o p o.source)
    (cpu : p.cpu = ⟨Layout.roPrice,[v,n,peer.val,recipient.val],m⟩) (mem : m.length = 64)
    (side : k.exact = .output)
    (addr : (k.order (snapshot p).input).recipient.getD (snapshot p).caller = recipient.val) :
    Checks o p tr (limit (snapshot p) k o.source tr peer n v) := by
  let i := (snapshot p).input
  have path : ReadPath code (snapshot p) ⟨Layout.roPrice,[v,n,peer.val,recipient.val],m⟩ 41
      ⟨if n ≤ (k.order (snapshot p).input).etherLimit ∧ v ≤ (k.order (snapshot p).input).limit
        then Layout.Path.collectO.start else 63,[v,n,peer.val,recipient.val],m⟩ := by
    apply plain
    intro e s _
    have check := Paths.maxima i e s v n peer.val recipient.val m
    simp only [within] at check
    exact check
  have e : (k.order (snapshot p).input).exact = .output := side
  split at path
  next ok =>
    have buy : ReadPath code (snapshot p) ⟨Layout.Path.collectO.start,[v,n,peer.val,recipient.val],m⟩ 17
        ⟨1395,[v,Layout.roCollected,v,n,peer.val,recipient.val],m⟩ :=
      plain fun e s _ => Paths.collectO i e s v n peer.val recipient.val m
    refine Checks.follow h cpu (path.trans buy) ?_
    unfold limit; simp only [settle,e,addr,ok.1,ok.2,↓reduceIte]
    exact collectOutput (peer:=peer) (recipient:=recipient) (eth:=n) (n:=v) (h.step _ _) rfl mem
      (Nat.lt_of_le_of_lt ok.2 (word_fits i 36))
  next bad =>
    refine Checks.deny h cpu path (by simp) ?_
    simp only [limit,settle,e]
    split
    · next le => rw [ite_eq_right (fun hh => bad ⟨hh,le⟩)]; rfl
    · rfl

end Hence.Market.Route
