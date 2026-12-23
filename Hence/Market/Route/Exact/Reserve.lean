import Hence.Market.Layout
import Hence.Market.Exact.Read
import Hence.Market.Route.Exact.Pricing
import Hence.Market.Route.Quote

namespace Hence.Market.Route.Costed
open World World.Execution
open Market.Exact (low)
open Liquidity (Live Origin)
open Peer (word)
set_option maxHeartbeats 900000
set_option maxRecDepth 35000

variable {o : Origin} {p : Process} {m : Bytes} {asset peer recipient : Address}
  {n x ret : Nat} {xs : List Nat}

def read (j : State) (p : Process) (asset : Address) (x ret : Nat) (xs : List Nat)
    (k : Process → Nat → Option Outcome) :=
  low j p (Query.fee p)
    (Market.Exact.query j p asset x ret xs (fun q => k q (EVM.read 32 q.cpu.memory)))

theorem read_eq (h : Live o p o.source) (token : DSL.Exchange.token o.source = asset.val)
    (cpu : p.cpu = ⟨Layout.query,x::ret::xs,m⟩) (mem : m.length ≤ 64)
    (width : xs.length ≤ 1016) (valid : ret ∈ EVM.jumpdests code) (j : State)
    (k : Process → Nat → Option Outcome)
    (tail : ∀ (q : Process) (r : Nat), Live o q o.source → snapshot q = snapshot p →
      q.cpu = ⟨ret,x::xs,q.cpu.memory⟩ → q.cpu.memory.length = 64 →
      EVM.read 32 q.cpu.memory = r → r < 2^256 → eval j q = k q r) :
    eval j p = read j p asset x ret xs k := by
  have slot : (project p.journal p.env.owner).current 0 = asset.val := h.rep.token.trans token
  rw [Query.checked h.img (by rw [cpu]) (x:=x) (by rw [cpu]) slot width valid]
  unfold read low
  split
  · rfl
  apply Market.Exact.read
  intro a r ran ok
  let q := Query.back p asset x ret xs a
  have kept := Query.preserved ran ok x ret xs
  have live : Live o q o.source :=
    ⟨kept.image.trans h.img,h.same,h.direct,h.rw,kept.locked.mpr h.busy,
      h.rep.same kept.storage,h.valid⟩
  have snap : snapshot q = snapshot p := by
    unfold snapshot
    rw [show q.journal.ledger = p.journal.ledger from kept.ledger]
    rfl
  have proof := tail q r live snap rfl (kept.size (by rw [cpu]; exact mem)) kept.mload
    (of_decide_eq_true (Wire.reply_fits (PeerCall.reply.mp ok)))
  exact proof.trans (congrArg (k q) kept.mload.symm)

def reserveIn (j : State) (p : Process) (asset peer recipient : Address) :=
  let q := Gate.back p Layout.query [peer.val,Layout.riReserve,recipient.val] 17
  low j p 17 (read j q asset peer.val Layout.riReserve [recipient.val]
    (fun t => inputPrice j t asset peer recipient))

theorem reserveIn_eq (h : Live o p o.source) (token : DSL.Exchange.token o.source = asset.val)
    (cpu : p.cpu = ⟨Layout.routeInputPricing,[peer.val,recipient.val],m⟩) (mem : m.length ≤ 64)
    (cash : (snapshot p).balance < 2^256) (positive : 0 < word (snapshot p).input 4)
    (j : State) : eval j p = reserveIn j p asset peer recipient := by
  have path : ReadPath code (snapshot p) ⟨Layout.routeInputPricing,[peer.val,recipient.val],m⟩ 17
      ⟨Layout.query,[peer.val,Layout.riReserve,recipient.val],m⟩ :=
    plain fun e s _ => Paths.queryInput _ _ _ _ _ _
  unfold reserveIn Gate.back
  rw [cpu]
  refine Market.Exact.adv (path p h.img rfl cpu) ?_
  refine read_eq (h.step _ _) token (x:=peer.val) (xs:=[recipient.val]) (ret:=Layout.riReserve) rfl mem
    (by simp) (by rw [destinations]; decide) j _ ?_
  intro q r live snap post size load fit
  change snapshot q = snapshot p at snap
  exact inputPrice_eq (peer:=peer) (recipient:=recipient) live token post size load fit
    (snap.symm ▸ cash) (snap.symm ▸ positive) j

def reserveOut (j : State) (p : Process) (asset peer recipient : Address) (n : Nat) :=
  let q := Gate.back p Layout.query [n,Layout.roReserve,peer.val,recipient.val] 22
  low j p 22 (read j q asset n Layout.roReserve [peer.val,recipient.val]
    (fun t r => outputPrice j t asset peer recipient r n))

theorem reserveOut_eq (h : Live o p o.source) (token : DSL.Exchange.token o.source = asset.val)
    (cpu : p.cpu = ⟨Layout.Path.queryOutput.start,[peer.val,recipient.val],m⟩) (mem : m.length = 64)
    (load : EVM.read 32 m = n) (cash : (snapshot p).balance < 2^256) (fit : n < 2^256)
    (j : State) : eval j p = reserveOut j p asset peer recipient n := by
  have path : ReadPath code (snapshot p) ⟨Layout.Path.queryOutput.start,[peer.val,recipient.val],m⟩ 22
      ⟨Layout.query,[n,Layout.roReserve,peer.val,recipient.val],m⟩ := by
    refine plain fun e s _ => ?_
    have ready := Paths.queryOutput (snapshot p).input e s peer.val recipient.val m (by omega)
    rw [List.drop_zero,load] at ready
    exact ready
  unfold reserveOut Gate.back
  rw [cpu]
  refine Market.Exact.adv (path p h.img rfl cpu) ?_
  refine read_eq (h.step _ _) token (x:=n) (xs:=[peer.val,recipient.val]) (ret:=Layout.roReserve) rfl (by omega)
    (by simp) (by rw [destinations]; decide) j _ ?_
  intro q r live snap post size load' reserve
  change snapshot q = snapshot p at snap
  exact outputPrice_eq (peer:=peer) (recipient:=recipient) (n:=n) live token post size load' reserve
    (snap.symm ▸ cash) fit j

end Hence.Market.Route.Costed
