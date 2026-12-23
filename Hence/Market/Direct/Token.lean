import Hence.Market.Layout
import Hence.Market.Direct.Finish
import Hence.Market.Direct.Limits

namespace Hence.Market.Direct
open World World.Execution
open Liquidity (Model Origin Live Prepared Answered)
open DSL.Exchange.Full.Liquidity (Trace Verdict ask stop)
open DSL.Exchange.Full.Trade
set_option maxRecDepth 40000
set_option maxHeartbeats 800000

def asset (s : DSL.State) (h : DSL.Exchange.Valid s) : Address :=
  ⟨DSL.Exchange.token s,h.metadata.token⟩

def askToken (s : DSL.State) (r : Transfer.Request)
    (k : List DSL.Service.Answer → Trace → Verdict)
    (tr : Trace) (rs : List DSL.Service.Answer) : Verdict :=
  ask s rs tr (DSL.Exchange.token s) r.signature r.args fun ok rest calls =>
    if ok = 1 then k rest calls else stop s rest calls

variable {o : Origin} {p : Process} {tr : Trace} {m : Bytes} {r : Transfer.Request}
  {ret n sold bought : Nat} {tail : List Nat} {to : Address}

theorem Checks.moved {k : List DSL.Service.Answer → Trace → Verdict}
    (h : Live o p o.source) (cpu : p.cpu = Token.start r ret tail m)
    (mem : m.length = 64) (fit : r.amount < 2^256)
    (sender : Token.same p r) (wide : tail.length ≤ 1016)
    (valid : ret ∈ EVM.jumpdests code)
    (again : ∀ q : Process, Live o q o.source →
      q.cpu = ⟨ret,tail,q.cpu.memory⟩ → 32 ≤ q.cpu.memory.length →
      q.env = {p.env with gas := q.env.gas} → ∀ t, Checks o q t (fun rs => k rs t)) :
    Checks o p tr (askToken o.source r k tr) := by
  let token := asset o.source h.valid
  have slot : (project p.journal p.env.owner).current 0 = token.val := h.rep.token
  have site : Prepared p token r ret tail := ⟨h.img,
    (Token.prepared h.img cpu mem fit slot sender wide).2,
    Token.checked h.img cpu mem fit slot sender wide valid⟩
  apply Checks.token site h.same h.rw fit
  · intro ex bad
    cases dec : Wire.decode .bool ex with
    | value v =>
      rw [dec] at bad
      have ne : v ≠ 1 := fun eq => bad (by rw [eq])
      cases r <;> simp [askToken,ask,Transfer.Request.signature,Wire.Decoded.reply,ne,stop]
      all_goals rfl
    | _ => cases r <;> rfl
  · intro a ran _
    have state := h.returned site ran
    obtain ⟨_,pos,len,same⟩ := site.returned ran
    have enough : 32 ≤ (Token.resumed p token r ret tail a).cpu.memory.length := by
      rw [len]
      cases r <;> simp only [Transfer.Request.size] <;> decide
    specialize again _ state pos enough same
    cases r <;> exact again _

theorem Checks.deliverTokens (h : Live o p o.source)
    (cpu : p.cpu = ⟨2358,[bought,sold,n,to.val],m⟩)
    (mem : m.length = 64) (fit : bought < 2^256) :
    Checks o p tr (fun rs =>
      sellETH o.source false p.env.sender.val to.val sold bought
        (if p.env.data.length = 0 then [] else [n]) rs tr) := by
  apply Checks.advance (sendTokens (snapshot p) m n to.val sold bought p h.img rfl cpu) rfl
  refine Checks.moved (r:=.transfer to bought) (ret:=2368) (m:=m)
    (tail:=[bought,sold,n,to.val])
    (k:=fun rs t => accept o.source false rs t "TokenPurchase" p.env.sender.val sold bought
      (if p.env.data.length = 0 then [] else [n]))
    (h.step _ _) rfl mem fit trivial (by simp) (by rw [destinations]; decide) ?_
  intro q live pos enough same t
  have halt := Checks.etherLog (tr:=t) live pos enough
  rw [same] at halt
  exact halt

theorem Checks.collectTokens (h : Live o p o.source)
    (cpu : p.cpu = ⟨Layout.sendEthDone,[sold,bought,n,to.val],m⟩)
    (mem : m.length = 64) (fit : sold < 2^256) :
    Checks o p tr (askToken o.source (.transferFrom p.env.sender p.env.owner sold)
      (fun rs t => accept o.source false rs t "EthPurchase" p.env.sender.val sold bought [n]) tr) := by
  apply Checks.advance (takeTokens (snapshot p) m n to.val sold bought p h.img rfl cpu) rfl
  refine Checks.moved (r:=.transferFrom p.env.sender p.env.owner sold) (ret:=Layout.ethPaid) (m:=m)
    (tail:=[sold,bought,n,to.val]) (h.step _ _) rfl mem fit ⟨rfl,rfl⟩ (by simp)
    (by rw [destinations]; decide) ?_
  intro q live pos enough same t
  have halt := Checks.tokenLog (tr:=t) live pos enough
  rw [same] at halt
  exact halt

end Hence.Market.Direct
