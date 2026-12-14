import FormalEVM.Market.Route.Exact.Quote
import FormalEVM.Market.Route.Factory
import FormalEVM.Market.Exact.Registry

namespace FormalEVM.Market.Route.Costed
open World World.Execution Exchange
open Market.Exact (low)
open Liquidity (Live Origin)
set_option maxHeartbeats 850000
set_option maxRecDepth 35000

variable {o : Origin} {p : Process} {asset target peer recipient : Address} {k : Kind}

def address (n : Nat) : Address := ⟨n % 2^160,Nat.mod_lt _ (by decide)⟩

theorem address_eq {n : Nat} (fit : n < 2^160) : (address n).val = n :=
  Nat.mod_eq_of_lt fit

def lookup (j : State) (p : Process) (k : Kind) (asset target peer recipient : Address) :=
  Market.Exact.registry j p target peer (start k.exact) [recipient.val]
    (fun t x => resolve j t k asset (address x) recipient)

theorem lookup_eq (h : Live o p o.source) (token : DSL.Exchange.token o.source = asset.val)
    (registry : DSL.Exchange.factory o.source = target.val)
    (cpu : p.cpu = ⟨1445,[peer.val,start k.exact,recipient.val],[]⟩)
    (cash : (snapshot p).balance < 2^256) (j : State) :
    eval j p = lookup j p k asset target peer recipient := by
  let q := Find.ready p peer (start k.exact) [recipient.val]
  let s := [start k.exact,recipient.val]
  have good : start k.exact ∈ EVM.jumpdests code := by
    rw [destinations]
    cases k.exact <;> decide
  have slot : (project p.journal p.env.owner).current Find.slot = target.val :=
    h.rep.factory.trans registry
  unfold lookup
  refine Market.Exact.find h.img (by rw [cpu]) (by rw [cpu]) slot (by simp) good j _ ?_
  intro a x ran dec
  have ans : (Wire.decode .address a.exit).reply = .returned x := by rw [dec]; rfl
  have fits : (address x).val = x := address_eq (of_decide_eq_true (Wire.reply_fits ans))
  let t := Market.Exact.afterFind p target peer (start k.exact) [recipient.val] a x
  have kept : q.journal.ledger = p.journal.ledger := by
    have warm := congrArg Calls.Journal.ledger (patch_project p.journal p.env.owner)
    exact warm
  obtain ⟨live,snap⟩ := inheritRead (q:=t) h rfl ((StaticRead.ledger ran s).trans kept)
  have size : t.cpu.memory.length = 64 := by
    have len : q.cpu.memory.length = 36 := by
      simp [q,Find.ready,applyStorage,Find.payload,cpu]
    change (StaticRead.memory q a.exit).length = 64
    rw [StaticRead.memory_length (by omega),len]
    rfl
  exact resolve_eq (p:=t) (k:=k) (peer:=address x) (recipient:=recipient) live token
    (by rw [fits]; rfl) (Nat.le_of_eq size) (snap.symm ▸ cash) j

def body (j : State) (p : Process) (k : Kind) (s : DSL.State) :=
  let d := snapshot p
  let asset := address (DSL.Exchange.token s)
  let target := address (DSL.Exchange.factory s)
  let peer := address (k.order d.input).address
  let recipient := address (recipientOf k d)
  if k.market = .token then lookup j p k asset target peer recipient
  else resolve j p k asset peer recipient

theorem body_eq (h : Live o p o.source)
    (cpu : p.cpu = k.body (snapshot p)) (ready : k.Ready (snapshot p))
    (cash : (snapshot p).balance < 2^256) (j : State) :
    eval j p = body j p k o.source := by
  have fit : recipientOf k (snapshot p) < 2^160 := by
    unfold recipientOf
    cases rr : (k.order (snapshot p).input).recipient with
    | some x => exact ready.1.2.recipient x rr
    | none => exact p.env.sender.isLt
  rw [shape] at cpu
  have token := (address_eq h.valid.metadata.token).symm
  unfold body
  dsimp only
  split
  next yes =>
    rw [ite_eq_left yes] at cpu
    refine lookup_eq h token (address_eq h.valid.metadata.factory).symm ?_ cash j
    rw [address_eq ready.1.2.address,address_eq fit]
    exact cpu
  next no =>
    rw [ite_eq_right no] at cpu
    refine resolve_eq (m:=[]) h token ?_ (by decide) cash j
    rw [address_eq ready.1.2.address,address_eq fit]
    exact cpu

end FormalEVM.Market.Route.Costed
