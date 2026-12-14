import FormalEVM.Market.Selector
import FormalEVM.Market.Refusal
import FormalEVM.Market.Frame
import FormalEVM.Market.Liquidity.Short
import FormalEVM.Market.Route.Entry
import FormalEVM.Market.Direct.Guard

namespace FormalEVM.Market
open World World.Execution IR
open DSL.Exchange.Full (program)
set_option maxRecDepth 32000
set_option maxHeartbeats 650000

variable {j : State} {f : Frame}

private theorem cheapDirect (k : Direct.Arm) : Direct.checkFee k + 5 ≤ 160 := by
  cases k with
  | receive => decide
  | ether e t | token e t => cases e <;> cases t <;> decide

private theorem cheapRoute (k : Route.Kind) : k.fee + 5 ≤ 160 := by
  unfold Route.Kind.fee
  split
  · split <;> decide
  · decide

private theorem badRoute {p : Process} {sig : Nat} (k : Route.Kind)
    (img : image p = code) (cpu : p.cpu = ⟨k.pc,[sig],[]⟩)
    (dirty : ¬ k.Clean (Pure.input p.env)) (j : State) :
    ∃ g, g ≤ 160 ∧ eval j p = Gate.rejected j p g := by
  obtain ⟨g,lim,stop⟩ := Route.inactive (k:=k) img cpu (fun ok => dirty ok.1) j
  exact ⟨g,Nat.le_trans lim (cheapRoute k),stop⟩

private theorem badDirect {p : Process} {sig : Nat} (k : Direct.Arm)
    (img : image p = code) (cpu : p.cpu = ⟨k.pc,[sig],[]⟩)
    (long : 4 ≤ p.env.data.length)
    (fail : DSL.Service.decode k.endpoint.types ((p.env.data.drop 4).map UInt8.toNat) = none)
    (j : State) : ∃ g, g ≤ 160 ∧ eval j p = Gate.rejected j p g := by
  have dirty := (Direct.Arm.decode_none (snapshot p) k long).mp fail
  obtain ⟨g,lim,stop⟩ := Direct.malformed (k:=k) img rfl cpu dirty j
  exact ⟨g,Nat.le_trans lim (cheapDirect k),stop⟩

private theorem rejectedEntry (free : j.ledger.state.transient f.owner 0 = 0)
    (pc : Nat) (go : run j f = continueAt j f pc) (bound : GatedBucket.fee plan f ≤ 255)
    (h : ∃ g, g ≤ 160 ∧ eval j (entered j f pc) = Gate.rejected j (entered j f pc) g) :
    Refusal j f := by
  obtain ⟨g,lim,stop⟩ := h
  exact refusedAt free go bound lim stop

theorem undecodable (native : Calls.precompile f.codeAt = false)
    (img : j.ledger.code f.codeAt = code) (free : j.ledger.state.transient f.owner 0 = 0)
    (x : Operation) (hit : x.Hit (Pure.input f))
    (bad : ServiceRoute.route program (Pure.input f) = (.invalid,[])) : Refusal j f := by
  have bound := (dispatch img native).2.2
  have go := hit.execution native img
  have fail := hit.invalid.mp bad
  cases x with
  | base m =>
    apply rejected (m:=m) native img free hit.base
    intro ok
    have dec := (Exchange.Service.Full.decodes (m:=m) (i:=Pure.input f)
      (xs:=StaticABI.args (Exchange.method m) (Pure.input f))).mpr ⟨ok,rfl⟩
    rw [bad] at dec
    exact (by cases dec.2)
  | liquidity b =>
    have short := (Liquidity.decode_none b _ hit.long).mp fail
    cases b with
    | true =>
      exact refusedAt (pc:=1501) free go bound (g:=46) (by decide)
        (Liquidity.addShort (sig:=Region.sig (Pure.input f)) (enteredImage img 1501) rfl short j)
    | false =>
      exact refusedAt (pc:=1774) free go bound (g:=34) (by decide)
        (Liquidity.removeShort (sig:=Region.sig (Pure.input f)) (enteredImage img 1774) rfl (.inl short) j)
  | routed k =>
    have dirty := (k.decode_none _ hit.long).mp fail
    apply rejectedEntry free k.pc go bound
    apply badRoute (sig:=Region.sig (Pure.input f)) k (enteredImage img k.pc) rfl
    rw [enteredInput]
    exact dirty
  | direct dir e to =>
    let k := Direct.Named.arm dir e to
    apply rejectedEntry free k.pc go bound
    exact badDirect (sig:=Region.sig (Pure.input f)) k (enteredImage img k.pc) rfl hit.long fail j

/-- For every ABI-invalid request the literal program declines to execute
    a method. There are no children, logs or committed changes, even on OOG. -/
theorem invalid (native : Calls.precompile f.codeAt = false)
    (img : j.ledger.code f.codeAt = code) (free : j.ledger.state.transient f.owner 0 = 0)
    (bad : ServiceRoute.route program (Pure.input f) = (.invalid,[])) : Refusal j f := by
  cases selection native img with
  | locked busy _ => exact (busy free).elim
  | empty _ _ spec _ => rw [bad] at spec; contradiction
  | unknown _ _ _ _ stop =>
    have bound := (dispatch img native).2.2
    exact refuse (g:=GatedBucket.fee plan f + 5) (by omega) stop
  | selected _ x hit _ => exact undecodable native img free x hit bad

end FormalEVM.Market
