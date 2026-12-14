import FormalEVM.Market.Liquidity.ExactPrice
import FormalEVM.Market.Exact.Read

/-! Exact costs and exits of the reserve read, including failure to
    execute the token frame and an invalid balance reply. -/
namespace FormalEVM.Market.Liquidity
open World World.Execution
open DSL.LP (supply)
set_option maxHeartbeats 450000
set_option maxRecDepth 48000

variable {o : Origin} {p : Process} {asset : Address}

def fetchResult (j : State) (p : Process) (asset : Address) (shares ret : Nat)
    (k : Process → Option Outcome) :=
  let t := fetching p shares ret
  Exact.low j p 17 <| Exact.low j t (Query.fee t) <| Exact.query j t asset shares ret [] k

theorem fetchExact (h : Live o p o.source) (shares ret : Nat) (k : Process → Option Outcome)
    (cont : ∀ q : Process, Live o q o.source → q.env = {p.env with gas := q.env.gas} →
      cash q = cash p → q.cpu = ⟨ret,[shares],q.cpu.memory⟩ → q.cpu.memory.length = 64 →
      eval o.entry q = k q) :
    readReserve o.entry p asset shares ret = fetchResult o.entry p asset shares ret k := by
  let t := fetching p shares ret
  unfold readReserve fetchResult Exact.low
  dsimp only
  split
  · rfl
  split
  · rfl
  apply Exact.read
  intro a n ran ok
  have safe := Query.preserved ran ok shares ret []
  have live : Live o (Query.back t asset shares ret [] a) o.source :=
    ⟨safe.image.trans h.img,h.same,h.direct,h.rw,safe.locked.mpr h.busy,
      h.rep.same safe.storage,h.valid⟩
  exact cont _ live rfl safe.balance rfl (safe.size (by change 0 ≤ 64; decide))

def moreCall (j : State) (s : DSL.State) (p : Process) (asset : Address) :=
  fetchResult j p asset (supply s) 1620 fun q =>
    depositResult j s q asset q.cpu.memory (EVM.read 32 q.cpu.memory)

theorem moreCallExact (h : Live o p o.source) (cpu : p.cpu = ⟨1612,[supply o.source],[]⟩)
    (word : cash p < EVM.modulus) (paid : p.env.value ≤ cash p)
    (coin : DSL.Exchange.token o.source = asset.val) :
    eval o.entry p = moreCall o.entry o.source p asset := by
  rw [reserveAdd (asset:=asset) h.img cpu (h.rep.token.trans coin)]
  unfold moreCall
  apply fetchExact h
  intro q live env cost pc len
  generalize q.env.gas = g at env
  exact depositExact live pc len (by rw [cost];exact word) (by rw [cost,env];exact paid) rfl coin

def lessCall (j : State) (s : DSL.State) (p : Process) (asset : Address) :=
  fetchResult j p asset (supply s) 1829 fun q =>
    withdrawResult j s q asset q.cpu.memory (EVM.read 32 q.cpu.memory)

theorem lessCallExact (h : Live o p o.source) (cpu : p.cpu = ⟨1821,[supply o.source],[]⟩)
    (word : cash p < EVM.modulus) (coin : DSL.Exchange.token o.source = asset.val) :
    eval o.entry p = lessCall o.entry o.source p asset := by
  rw [reserveRemove (asset:=asset) h.img cpu (h.rep.token.trans coin)]
  unfold lessCall
  apply fetchExact h
  intro q live _ cost pc len
  exact withdrawExact live pc len (by rw [cost];exact word) rfl coin

end FormalEVM.Market.Liquidity
