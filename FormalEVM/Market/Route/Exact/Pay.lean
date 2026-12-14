import FormalEVM.Market.Route.Collect
import FormalEVM.Market.Exact

namespace FormalEVM.Market.Route.Costed
open World World.Execution
open Liquidity (Live Origin pulling)
open Market.Exact (low)
open Peer (Mode word)
set_option maxRecDepth 36000
set_option maxHeartbeats 800000

variable {o : Origin} {p : Process} {mode : Mode} {eth n : Nat}
  {asset peer recipient : Address} {m : Bytes}

/-- A child can leave a different account balance and additional logs.
    Continue using the actual returned journal, even across the last LOG. -/
def pay (j : State) (mode : Mode) (eth : Nat) (peer recipient : Address)
    (p : Process) : Option Outcome :=
  let i := Pure.input p.env
  let q := mode.ready p eth peer recipient []
  let s := mode.stack eth peer recipient []
  let args := mode.data i recipient
  low j p (mode.cost i p.cpu.memory) <|
    if PeerCall.invalid q peer eth then some ⟨j,.exception,0,q.observations⟩
    else if PeerCall.denied q eth then Gate.rejected j (PeerCall.declined q peer eth s) 32
    else (run (PeerCall.entry q peer eth) (PeerCall.child q peer eth args)).bind fun a =>
      let fin := PeerCall.finish q peer eth args s a
      match PeerCall.result a.exit with
      | none => Gate.rejected j fin 32
      | some n =>
        let t := PeerCall.proceed fin s
        low j fin 27 (Gate.finalResult j t (charge mode + 2023)
          (settled t (sold mode i) eth) (.returned (EVM.write 32 (answer mode n))))

theorem deliver (h : Live o p o.source)
    (pc : p.cpu.pc = mode.start) (stack : p.cpu.stack = mode.stack eth peer recipient [])
    (j : State) : eval j p = pay j mode eth peer recipient p := by
  have width : (mode.stack eth peer recipient []).length ≤ 1017 := by
    cases mode <;> simp [Mode.stack,Mode.words]
  let q := mode.ready p eth peer recipient []
  let s := mode.stack eth peer recipient []
  let args := mode.data (Pure.input p.env) recipient
  rw [mode.checked h.img pc stack width]
  unfold Peer.Mode.invoke pay low
  dsimp only
  split
  · rfl
  split
  · rfl
  split
  · rfl
  apply Market.Exact.bind
  intro a ran
  cases ok : PeerCall.result a.exit with
  | none =>
    simp only [PeerCall.settle,ok]
    rfl
  | some n =>
    let fin := PeerCall.finish q peer eth args s a
    have live : Live o q o.source := h.step _ _
    have room : 32 ≤ q.cpu.memory.length := (mode.site h.img width).room
    have full : 32 ≤ (StaticRead.memory q a.exit).length :=
      Nat.le_trans room (Nat.le_trans (StaticRead.padded q) (Nat.le_of_eq (StaticRead.memory_length room a.exit).symm))
    simp only [PeerCall.settle,ok,Option.isSome_some,↓reduceIte]
    exact congrArg (low j fin 27) (purchased (mode:=mode) (eth:=eth) (peer:=peer) (recipient:=recipient)
      (p:=PeerCall.proceed fin s) ((paid live ran s).step _ _) rfl rfl full
      (PeerCall.mload ok q peer eth args s) j)

def collect (j : State) (p : Process) (asset : Address) (mode : Mode) (n eth : Nat)
    (peer recipient : Address) : Option Outcome :=
  Market.Exact.token j p asset (pulling p n) mode.start (mode.stack eth peer recipient [])
    (pay j mode eth peer recipient)

theorem collect_eq (h : Live o p o.source) (addr : DSL.Exchange.token o.source = asset.val)
    (cpu : p.cpu = collectFrame mode n eth peer recipient m)
    (mem : m.length = 64) (fit : n < 2^256) (j : State) :
    eval j p = collect j p asset mode n eth peer recipient := by
  have ready := site h cpu mem fit
  rw [show (⟨DSL.Exchange.token o.source,h.valid.metadata.token⟩ : Address) = asset
      from Fin.ext addr] at ready
  apply Market.Exact.call ready
  intro a ran _
  exact deliver (mode:=mode) (eth:=eth) (peer:=peer) (recipient:=recipient)
    (h.returned ready ran) rfl rfl j

end FormalEVM.Market.Route.Costed
