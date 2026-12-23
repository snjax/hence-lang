import Hence.Market.Layout
import Hence.Market.Route.Forward

namespace Hence.Market.Route
open World World.Execution
open DSL.Exchange.Full.Liquidity (Trace Verdict ask stop transferFrom)
open DSL.Exchange.Full.Route (forward)
open Liquidity (Live Model Origin Prepared pulling)
open Peer (Mode word)
set_option maxRecDepth 32000
set_option maxHeartbeats 1000000

variable {o : Origin} {p : Process} {peer recipient : Address} {m : Bytes}
  {eth n : Nat} {tr : Trace} {mode : Mode}

def collectFrame (mode : Mode) (n eth : Nat) (peer recipient : Address) (m : Bytes) : EVM.Frame :=
  ⟨1395,n :: mode.start :: mode.stack eth peer recipient [],m⟩

theorem site (h : Live o p o.source)
    (cpu : p.cpu = collectFrame mode n eth peer recipient m)
    (mem : m.length = 64) (fit : n < 2^256) :
    Prepared p ⟨DSL.Exchange.token o.source,h.valid.metadata.token⟩ (pulling p n)
      mode.start (mode.stack eth peer recipient []) := by
  have start : p.cpu = Token.start (pulling p n) mode.start (mode.stack eth peer recipient []) m := cpu
  have sender : Token.same p (pulling p n) := ⟨rfl,rfl⟩
  have width : (mode.stack eth peer recipient []).length ≤ 1016 := by
    cases mode <;> simp [Mode.stack,Mode.words]
  let asset : Address := ⟨DSL.Exchange.token o.source,h.valid.metadata.token⟩
  have slot : (project p.journal p.env.owner).current 0 = asset.val := h.rep.token
  exact ⟨h.img,(Token.prepared h.img start mem fit slot sender width).2,
    Token.checked h.img start mem fit slot sender width (by rw [destinations]; cases mode <;> simp only [Mode.start] <;> decide)⟩

def buy (p : Process) (mode : Mode) (eth : Nat) (peer recipient : Address)
    (s : DSL.State) (tr : Trace) : Model :=
  fun rs => ask s rs tr (DSL.Exchange.token s) transferFrom
    [p.env.sender.val,p.env.owner.val,sold mode (Pure.input p.env)] fun ok rest calls =>
      if ok = 1 then pay p mode eth peer recipient s calls rest else stop s rest calls

theorem collect (h : Live o p o.source)
    (cpu : p.cpu = collectFrame mode (sold mode (Pure.input p.env)) eth peer recipient m)
    (mem : m.length = 64) (fit : sold mode (Pure.input p.env) < 2^256) :
    Checks o p tr (buy p mode eth peer recipient o.source tr) := by
  have ready := site h cpu mem fit
  refine collect_checked ready h.same h.rw fit ?_ ?_
  · intro ex bad
    cases dec : Wire.decode .bool ex with
    | value v =>
      have ne : v ≠ 1 := by rintro rfl; exact bad dec
      simp only [buy,ask,transferFrom,Wire.Decoded.reply,ne,↓reduceIte]
      split <;> rfl
    | _ => rfl
  · intro a ran _
    exact deliver (mode:=mode) (eth:=eth) (peer:=peer) (recipient:=recipient)
      (h.returned ready ran) rfl rfl

theorem collectInput (h : Live o p o.source)
    (cpu : p.cpu = ⟨1395,[word (Pure.input p.env) 4,Layout.riCollected,eth,peer.val,recipient.val],m⟩)
    (mem : m.length = 64) :
    Checks o p tr (fun rs => forward (ambient (snapshot p)) o.source p.env.sender.val peer.val
      .input (word (Pure.input p.env) 4) eth (word (Pure.input p.env) 36)
      (word (Pure.input p.env) 100) recipient.val false rs tr) :=
  collect (mode:=.input) (eth:=eth) (peer:=peer) (recipient:=recipient)
    h cpu mem (word_fits _ _)

theorem collectOutput (h : Live o p o.source)
    (cpu : p.cpu = ⟨1395,[n,Layout.roCollected,n,eth,peer.val,recipient.val],m⟩)
    (mem : m.length = 64) (fit : n < 2^256) :
    Checks o p tr (fun rs => forward (ambient (snapshot p)) o.source p.env.sender.val peer.val
      .output n eth (word (Pure.input p.env) 4) (word (Pure.input p.env) 100)
      recipient.val false rs tr) :=
  collect (mode:=.output n) (eth:=eth) (peer:=peer) (recipient:=recipient) h cpu mem fit

end Hence.Market.Route
