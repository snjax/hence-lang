import PoolTrace
import FormalEVM.V1.Custody

/-! From an accepted CALL in the EVMLean state to a transfer admitted by
    the token DSL. Scopes are explicit, including slot separation. -/
namespace FormalEVM.Bridge.ERC20.Pool
open Ethereum (State UInt256 AccountAddress AccountMap)
open FormalEVM.EVM
open FormalEVM.Token
open FormalEVM.V1 (Packet Asset Child)
open Slots.Token.Runtime (rt)
set_option maxHeartbeats 800000
set_option maxRecDepth 16000

variable {s : State} {p : Packet} {coin other : AccountAddress} {tail : List UInt256}
  {keys : Scope} {z z' : DSL.State} {a b : AccountMap}

def Book (keys : Scope) (a : AccountMap) (coin : AccountAddress) (z : DSL.State) : Prop :=
  ∃ user, a.get? coin = some user ∧
    ∀ c, keys c → (user.storage.getD (.ofNat c.slot) ⟨0⟩).toNat = z c.key

theorem Book.same (h : Book keys a coin z) (same : b.get? coin = a.get? coin) :
    Book keys b coin z := by
  unfold Book
  rw [same]
  exact h

theorem Book.resident (h : Book keys s.accountMap coin z) (own : s.executionEnv.codeOwner = coin) :
    Resident keys s z := by
  subst coin
  obtain ⟨a,eq,rep⟩ := h
  refine ⟨⟨a,eq⟩,fun c hc => ?_⟩
  rw [Reading,storage,Slots.owner eq]
  exact rep c hc

theorem book (h : Resident keys s z) (own : s.executionEnv.codeOwner = coin) :
    Book keys s.accountMap coin z := by
  subst coin
  obtain ⟨⟨a,eq⟩,rep⟩ := h
  refine ⟨a,eq,fun c hc => ?_⟩
  have r := rep c hc
  rwa [Reading,storage,Slots.owner eq] at r

structure Tracks (keys : Scope) (sender : Nat) : Prop where
  balances : Move.Layout keys sender 256
  approval : keys (.allowance sender 256)
  separate : Apart keys (.allowance sender 256)

theorem Tracks.covers (h : Tracks keys p.sender.val) {e : Storage.Env} (caller : e.caller = 256)
    (pool : p.pool = 256) (fits : p.amount < modulus) :
    Covers keys p.input e p.method := by
  have args := p.amount_args fits
  rw [Packet.method] at args ⊢
  rw [Packet.args,pool] at args
  cases kind : p.collect <;> rw [kind] at args
  · change [arg p.input 4, arg p.input 36] = [p.sender.val,p.amount] at args
    change Move.Layout keys e.caller (arg p.input 4)
    rw [caller,(List.cons.inj args).1]
    exact ⟨h.balances.dest,h.balances.source,h.balances.credit,h.balances.debit⟩
  · change [arg p.input 4,arg p.input 36,arg p.input 68] = [p.sender.val,256,p.amount] at args
    obtain ⟨src,rest⟩ := List.cons.inj args
    change Move.Layout keys (arg p.input 4) (arg p.input 36) ∧
      keys (.allowance (arg p.input 4) e.caller) ∧ Apart keys (.allowance (arg p.input 4) e.caller)
    rw [caller,src,(List.cons.inj rest).1]
    exact ⟨h.balances,h.approval,h.separate⟩

def Paid (coin : AccountAddress) (p : Packet) (z z' : DSL.State)
    (start finish : List Storage.Log) : Prop :=
  ∃ events, DSL.Examples.Token.admits (method p.method).name
      {args := p.args,sender := 256,read := z} [] ⟨.success 1,events⟩ z' ∧
    Token.Trace {self := coin.val} {logs := start} events finish

theorem Paid.child {start finish : List Storage.Log} (h : Paid coin p z z' start finish) :
    Child z (method p.method).name p.args z' := by
  obtain ⟨events,step,_⟩ := h
  exact ⟨events,step⟩

private theorem logs {e : Storage.Env} {st : Storage.State} {events : List DSL.Effect}
    {finish : List Storage.Log} (trace : Token.Trace e st events finish) :
    Token.Trace {self := e.self} {logs := st.logs} events finish := by
  cases trace with
  | none => exact .none
  | event decl => exact .event decl

theorem Ready.paid (h : Ready s p coin other tail) (rw : s.executionEnv.perm = true)
    (valid : Asset z) (before : Book keys s.accountMap coin z) (coverage : Tracks keys p.sender.val)
    (accepted : Pass p coin tail s) :
    let t := after p coin tail s
    ∃ next, Book keys t.accountMap coin next ∧ Paid coin p z next (journal s) (journal t) := by
  have pool : p.pool = 256 := h.pool.symm.trans h.self
  have own : ((child p coin tail s).start rt).executionEnv.codeOwner = coin := h.env.2.1
  have state : Resident keys ((child p coin tail s).start rt) z := Book.resident before own
  have layout := coverage.covers (e:=Slots.env ((child p coin tail s).start rt))
    (by change (child p coin tail s).source.val = 256; rw [h.env.1,pool]; rfl) pool h.amount
  obtain ⟨out,next,spec,_,delivery⟩ := h.dispatch keys z valid.reachable state layout
  have allowed := (spec _ _).mpr ⟨rfl,rfl⟩
  have ty : (method p.method).output = .bool := by
    cases p with | mk collect => cases collect <;> rfl
  rw [ty] at delivery
  cases delivery with
  | revert | readonly =>
    exact False.elim (h.fails keys z _ valid.reachable state layout allowed accepted)
  | @commit v events _ _ _ _ _ encoded =>
    cases encoded
    have depth : s.executionEnv.depth < 1024 := by
      by_contra d
      exact tooDeep d accepted
    have sent : raw p coin tail s = (child p coin tail s).send := by
      rw [raw,Site.reply,ite_eq_left (show (atCall s).executionEnv.depth < 1024 from depth)]
      rfl
    obtain ⟨_,_,_,run⟩ := h.moves keys z _ _ valid.reachable state layout allowed
    split at run
    · exact False.elim (fail (sent.trans run) rfl accepted)
    obtain ⟨t,report,_,same,rep,trace,_⟩ := run
    have map : (after p coin tail s).accountMap = t.accountMap := congrArg Prod.fst (sent.trans report)
    have sub : (after p coin tail s).substate = t.substate := congrArg (fun r => r.2.2.1) (sent.trans report)
    dsimp only
    rw [map]
    refine ⟨_,book rep (by rw [same.env,own]),events,?_,?_⟩
    · rw [Admitted,pool,rw] at allowed
      exact allowed
    · unfold journal
      rw [sub]
      have l := logs trace
      rw [show (Slots.env ((child p coin tail s).start rt)).self = coin.val from
        congrArg (fun a : AccountAddress => a.val) own] at l
      exact l

end FormalEVM.Bridge.ERC20.Pool
