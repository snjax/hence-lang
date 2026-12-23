import Hence.Market.Layout
import Hence.Market.Direct.Token
import Hence.Market.Exact

namespace Hence.Market.Direct.Meter
open World World.Execution
open Liquidity (Origin Live Prepared)
set_option maxRecDepth 35000
set_option maxHeartbeats 650000

variable {o : Origin} {p : Process} {m : Bytes} {r : Transfer.Request}
  {ret n sold bought : Nat} {tail : List Nat} {to : Address}

private theorem moved (h : Live o p o.source)
    (cpu : p.cpu = Token.start r ret tail m)
    (mem : m.length = 64) (fit : r.amount < 2^256)
    (sender : Token.same p r) (wide : tail.length ≤ 1016)
    (valid : ret ∈ EVM.jumpdests code) (k : Process → Option Outcome)
    (again : ∀ q : Process, Live o q o.source →
      q.cpu = ⟨ret,tail,q.cpu.memory⟩ → 32 ≤ q.cpu.memory.length → eval o.entry q = k q) :
    eval o.entry p = Exact.token o.entry p (asset o.source h.valid) r ret tail k := by
  let token := asset o.source h.valid
  have slot : (project p.journal p.env.owner).current 0 = token.val := h.rep.token
  have site : Prepared p token r ret tail := ⟨h.img,
    (Token.prepared h.img cpu mem fit slot sender wide).2,
    Token.checked h.img cpu mem fit slot sender wide valid⟩
  refine Exact.call site o.entry k ?_
  intro a ran _
  obtain ⟨_,pos,len,_⟩ := site.returned ran
  refine again _ (h.returned site ran) pos ?_
  rw [len]
  cases r <;> simp only [Transfer.Request.size] <;> decide

def deliver (j : State) (token : Address) (sold bought n : Nat) (to : Address)
    (p : Process) : Option Outcome :=
  let tail := [bought,sold,n,to.val]
  let request := Transfer.Request.transfer to bought
  let q := next p 21 (Token.start request 2368 tail p.cpu.memory) p.journal
  Exact.low j p 21 (Exact.token j q token request 2368 tail fun t =>
    Gate.finalResult j t (if t.env.data.length = 0 then 2007 else 2030) (paid t sold bought)
      (.returned (if t.env.data.length = 0 then [] else EVM.write 32 n)))

theorem delivered (h : Live o p o.source)
    (cpu : p.cpu = ⟨2358,[bought,sold,n,to.val],m⟩)
    (mem : m.length = 64) (fit : bought < 2^256) :
    eval o.entry p = deliver o.entry (asset o.source h.valid) sold bought n to p := by
  unfold deliver
  rw [show p.cpu.memory = m by rw [cpu]]
  apply Exact.adv (sendTokens (snapshot p) m n to.val sold bought p h.img rfl cpu)
  refine moved (r:=.transfer to bought) (ret:=2368) (m:=m) (tail:=[bought,sold,n,to.val])
    (h.step _ _) rfl mem fit trivial (by simp) (by rw [destinations]; decide) _ ?_
  intro q live pos enough
  exact tokenPaid live.img pos enough live.rw o.entry

def collect (j : State) (token : Address) (sold bought n : Nat) (to : Address)
    (p : Process) : Option Outcome :=
  let tail := [sold,bought,n,to.val]
  let request := Transfer.Request.transferFrom p.env.sender p.env.owner sold
  let q := next p 17 (Token.start request Layout.ethPaid tail p.cpu.memory) p.journal
  Exact.low j p 17 (Exact.token j q token request Layout.ethPaid tail fun t =>
    Gate.finalResult j t 2023 (settled t sold bought) (.returned (EVM.write 32 n)))

theorem collected (h : Live o p o.source)
    (cpu : p.cpu = ⟨Layout.sendEthDone,[sold,bought,n,to.val],m⟩)
    (mem : m.length = 64) (fit : sold < 2^256) :
    eval o.entry p = collect o.entry (asset o.source h.valid) sold bought n to p := by
  unfold collect
  rw [show p.cpu.memory = m by rw [cpu]]
  apply Exact.adv (takeTokens (snapshot p) m n to.val sold bought p h.img rfl cpu)
  refine moved (r:=.transferFrom p.env.sender p.env.owner sold) (ret:=Layout.ethPaid) (m:=m)
    (tail:=[sold,bought,n,to.val]) (h.step _ _) rfl mem fit ⟨rfl,rfl⟩ (by simp)
    (by rw [destinations]; decide) _ ?_
  intro q live pos enough
  exact ethPaid live.img pos (by simp) enough live.rw o.entry

end Hence.Market.Direct.Meter
