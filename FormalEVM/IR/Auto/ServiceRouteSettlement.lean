import FormalEVM.IR.Auto.ServiceRoutes
import FormalEVM.IR.Auto.ServicePeerCompletion
import FormalEVM.Market.Exact.Common

/-! Resume from a priced route. The source bounds decide whether to collect,
    including when the list is empty. The cost witness is a path to the
    actual branch target and works at every gas budget. -/
namespace FormalEVM.IR.Auto
open EVM World.Execution
open World hiding Bytes

namespace ServiceReplay.CheckedPath

def Metered (code : Bytes) (d : Snapshot) (src : EVM.Frame) (ok : Bool)
    (dst : EVM.Frame) (reject fee : Nat) : Prop :=
  if ok then ReadPath code d src fee dst
  else ∃ xs : List Nat, xs.length ≤ 1022 ∧ ReadPath code d src fee ⟨reject,xs,dst.memory⟩

def resume (j : State) (p : Process) (ok : Bool) (dst : EVM.Frame) (fee : Nat)
    (k : Process → Option Outcome) : Option Outcome :=
  if ok then Market.Exact.low j p fee (k (next p fee dst p.journal))
  else Gate.rejected j p (fee + 5)

theorem meter {code m : Bytes} {d : Snapshot} {src : EVM.Frame} {ok : Bool}
    {finish reject : Nat} {xs : List Nat}
    (path : CheckedPath code d src (ok = true) finish reject xs m) :
    ∃ fee, Metered code d src ok ⟨finish,xs,m⟩ reject fee := by
  unfold CheckedPath at path
  by_cases h : ok = true
  · rw [ite_eq_left h] at path
    obtain ⟨g,steps⟩ := path
    exact ⟨g,by rw [Metered,ite_eq_left h]; exact steps⟩
  · rw [ite_eq_right h] at path
    obtain ⟨g,ys,room,steps⟩ := path
    exact ⟨g,by rw [Metered,ite_eq_right h]; exact ⟨ys,room,steps⟩⟩

/-- Use the same verified guard path for any continuation, preserving
    short budgets, the REVERT cost and unsupported child executions. -/
theorem Metered.eval {code : Bytes} {p : Process} {src dst : EVM.Frame} {ok : Bool} {reject g : Nat}
    (trace : Metered code (snapshot p) src ok dst reject g)
    (deny : Gate.Deny code reject) (img : image p = code) (cpu : p.cpu = src)
    (j : State) (k : Process → Option Outcome)
    (cont : let b := next p g dst p.journal; eval j b = k b) :
    eval j p = resume j p ok dst g k := by
  unfold Metered at trace
  unfold resume
  split at trace <;> rename_i h
  · rw [ite_eq_left h]
    exact Market.Exact.adv (trace p img rfl cpu) cont
  · rw [ite_eq_right h]
    obtain ⟨ys,room,steps⟩ := trace
    subst code
    exact Gate.Deny.linear (q := next p g ⟨reject,ys,dst.memory⟩ p.journal)
      (s := ys) (m := dst.memory) deny (steps p rfl rfl cpu) rfl room j

end ServiceReplay.CheckedPath

namespace ServiceRouteSettlement
open ServiceRoutes ServiceReplay
open DSL.Exchange (Exact)
open Market.Peer (Mode)
set_option maxRecDepth 12000
set_option maxHeartbeats 550000

def mode (kind : Exact) (price : Nat) : Mode :=
  if kind == .input then .input else .output price

def value (kind : Exact) (price quote : Nat) := if kind == .input then price else quote

def stack (kind : Exact) (price quote : Nat) (peer recipient : Address) :=
  (mode kind price).stack (value kind price quote) peer recipient []

def accepts (r : Hop) (d : Snapshot) (price quote : Nat) :=
  r.limits.all (·.holds d.input price quote)

def target (d : Snapshot) (sites : Settlements) (collect : Nat) (kind : Exact)
    (price quote : Nat) (peer recipient : Address) (m : Bytes) : EVM.Frame :=
  let sold := if kind == .input then arg d 0 else price
  ⟨collect,sold :: (sites kind).collected :: stack kind price quote peer recipient,m⟩

def outcome (raw : List Nat) (deps : DSL.Service.Imports) (code : Bytes) (sites : Settlements)
    (collect perform gas paid peerInput peerOutput : Nat) (j : State) (p : Process) (r : Hop)
    (price quote : Nat) (token peer recipient : Address) (fee : Nat) :=
  let how := mode r.exact price
  let s := ServicePeerPayment.site ⟨(sites .input).collected,peerInput⟩
    ⟨(sites .output).collected,peerOutput⟩ how
  CheckedPath.resume j p (accepts r (snapshot p) price quote)
    (target (snapshot p) sites collect r.exact price quote peer recipient p.cpu.memory) fee fun q =>
      ServiceCharge.outcome j q perform gas s.collected (ServiceCharge.amount q how) token
        (stack r.exact price quote peer recipient) fun b =>
          ServicePeerCompletion.outcome j b s code paid (ServiceCompletion.event raw deps "EthPurchase")
            how (value r.exact price quote) peer recipient

abbrev Fee := Snapshot → Nat → Nat → Address → Address → Bytes → Nat

def Paths (code : Bytes) (reject collect : Nat) (sites : Settlements) (r : Hop) (fee : Fee) : Prop :=
  ∀ (d : Snapshot) price quote peer recipient m, Region.sig d.input = ServiceRoute.tag r.endpoint →
    CheckedPath.Metered code d
    ⟨(sites r.exact).price,stack r.exact price quote peer recipient,m⟩
    (accepts r d price quote) (target d sites collect r.exact price quote peer recipient m)
    reject (fee d price quote peer recipient m)

def Settles (raw : List Nat) (deps : DSL.Service.Imports) (code : Bytes) (sites : Settlements)
    (collect perform gas paid peerInput peerOutput : Nat) (r : Hop) (fee : Fee) : Prop :=
  ∀ (p : Process) (price quote : Nat) (token peer recipient : Address) (m : Bytes),
    image p = code → p.cpu = ⟨(sites r.exact).price,stack r.exact price quote peer recipient,m⟩ →
    m.length = 64 → price < 2^256 → (project p.journal p.env.owner).current 0 = token.val →
    p.env.readOnly = false → Region.sig (snapshot p).input = ServiceRoute.tag r.endpoint → ∀ j,
    World.Execution.eval j p = outcome raw deps code sites collect perform gas paid
      peerInput peerOutput j p r price quote token peer recipient
        (fee (snapshot p) price quote peer recipient m)

variable {raw : List Nat} {deps : DSL.Service.Imports} {code : Bytes}
  {collect perform gas reject paid tokenPaid done reply peerInput peerOutput : Nat}
  {r : Hop} {sites : Settlements}

theorem paths (priced : r.priced code reject collect (sites r.exact)) :
    ∃ fee, Paths code reject collect sites r fee := by
  have bound (d : Snapshot) (price quote : Nat) (peer recipient : Address) (m : Bytes)
      (hit : Region.sig d.input = ServiceRoute.tag r.endpoint) :
      ∃ g, CheckedPath.Metered code d
        ⟨(sites r.exact).price,stack r.exact price quote peer recipient,m⟩
        (accepts r d price quote) (target d sites collect r.exact price quote peer recipient m)
        reject g := by
    have path := priced d hit price quote peer.val recipient.val m
    unfold target
    apply CheckedPath.meter
    cases kind : r.exact <;> rw [kind] at path <;> exact path
  refine ⟨fun d x y a b m => if hit : Region.sig d.input = ServiceRoute.tag r.endpoint
      then (bound d x y a b m hit).choose else 0, ?_⟩
  intro d x y a b m hit
  simp only [dite_eq_left hit]
  exact (bound d x y a b m hit).choose_spec

theorem Paths.eval {fee : Fee} (proof : Paths code reject collect sites r fee)
    (charge : ServiceCharge.Certificate code reject collect perform gas)
    (payment : ServicePeerPayment.Certificate code reject paid
      ⟨(sites .input).collected,peerInput⟩ ⟨(sites .output).collected,peerOutput⟩)
    (logs : ServiceCompletion.Certificate raw deps code tokenPaid paid done reply) :
    Settles raw deps code sites collect perform gas paid peerInput peerOutput r fee := by
  intro p price quote token peer recipient m img cpu mem fit slot rw hit j
  have step := proof (snapshot p) price quote peer recipient m hit
  unfold outcome
  rw [show p.cpu.memory = m by rw [cpu]]
  refine step.eval payment.gate.deny img cpu j _ ?_
  intro q
  refine charge.routedComplete payment logs (mode r.exact price) (value r.exact price quote)
    peer recipient (p := q) (m := m) img ?_ mem ?_ slot rw j
  · dsimp only [q,next]
    cases r.exact <;> rfl
  · cases r.exact
    · exact EVM.read_lt 32 _
    · exact fit

theorem eval (priced : r.priced code reject collect (sites r.exact))
    (charge : ServiceCharge.Certificate code reject collect perform gas)
    (payment : ServicePeerPayment.Certificate code reject paid
      ⟨(sites .input).collected,peerInput⟩ ⟨(sites .output).collected,peerOutput⟩)
    (logs : ServiceCompletion.Certificate raw deps code tokenPaid paid done reply) :
    ∃ fee, Paths code reject collect sites r fee ∧
      Settles raw deps code sites collect perform gas paid peerInput peerOutput r fee := by
  obtain ⟨fee,proof⟩ := paths priced
  exact ⟨fee,proof,proof.eval charge payment logs⟩

end ServiceRouteSettlement
end FormalEVM.IR.Auto
