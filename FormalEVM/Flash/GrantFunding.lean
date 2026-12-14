import FormalEVM.Flash.GrantBoot
import FormalEVM.Token.MoveBound

namespace FormalEVM.Flash.GrantFunding
open World World.Execution
open DSL.Examples.Token (bal sendPlan sendNext)
set_option maxRecDepth 12000
set_option maxHeartbeats 500000
attribute [local irreducible] Token.arg

def packet (a : Address) (n : Nat) : V1.Packet := ⟨false,a,30,n,0⟩

def frame (who a : Address) (n : Nat) : Frame :=
  ⟨30,30,who,0,(packet a n).input.data,Token.MaxGas.reserve,false⟩

def nextState (z : System) (who a : Address) (n : Nat) : System :=
  ⟨z.lender,sendNext z.token who.val a.val n false⟩

def effects (who a : Address) (n : Nat) : List DSL.Effect :=
  [.log "Transfer" [who.val,a.val,n]]

variable [ClientSite]

structure Payment (k : Token.Scope) (j : State) (z : System) (who a : Address) (n : Nat)
    (out : Outcome) : Prop where
  run : Execution.run j (frame who a n) = some out
  returned : out.exit = .returned (EVM.write 32 1)
  effect : DSL.Examples.Token.admits "transfer"
    {sender := who.val, read := z.token, args := [a.val,n]} []
    ⟨.success 1,effects who a n⟩ (nextState z who a n).token
  emitted : Token.Trace (context j (frame who a n)) (project j 30)
    (effects who a n) out.pending.ledger.state.logs
  link : Linked k out.pending (nextState z who a n)

variable {k : Token.Scope} {j : State} {z : System} {who a : Address} {n : Nat}

private theorem send (h : Linked k j z)
    (layout : Token.Move.Layout k who.val a.val)
    (src : who.val ≠ 0) (dst : a.val ≠ 0)
    (word : n < EVM.modulus) (cash : n ≤ z.token (bal who.val)) :
    Token.Receipt k .bool (packet a n).input (context j (frame who a n)) (project j 30)
      z.token ⟨.success 1,effects who a n⟩ (nextState z who a n).token ∧
    DSL.Examples.Token.admits "transfer"
      {sender := who.val, read := z.token, args := [a.val,n]} []
      ⟨.success 1,effects who a n⟩ (nextState z who a n).token := by
  let p := packet a n
  have dec : Token.Decodes .transfer p.input := p.decodes word
  have args : [Token.arg p.input 4,Token.arg p.input 36] = [a.val,n] := p.amount_args word
  obtain ⟨d,v⟩ := List.cons.inj args
  have amount := (List.cons.inj v).1
  let e := context j (frame who a n)
  have layout' : Token.Move.Layout k e.caller (Token.arg p.input 4) := d.symm ▸ layout
  have write := Token.transferReceipt dec h.asset.valid.valid.1 h.asset.rep layout'
  have answer : (sendPlan z.token who.val a.val n false).toOutcome =
      ⟨.success 1,effects who a n⟩ := by
    rw [sendPlan,ite_eq_right src,ite_eq_right dst,ite_eq_right (fun no => no cash)]; rfl
  rw [d,amount,show e.caller = who.val from rfl,show e.static = false from rfl,answer] at write
  exact ⟨write,(DSL.Examples.Token.transfer_iff (isStatic := false) h.asset.valid.valid.1
    who.isLt a.isLt word).mpr ⟨answer.symm,rfl⟩⟩

theorem transfer (h : Linked k j z)
    (layout : Token.Move.Layout k who.val a.val)
    (src : who.val ≠ 0) (dst : a.val ≠ 0)
    (word : n < EVM.modulus) (cash : n ≤ z.token (bal who.val)) :
    ∃ out, Payment k j z who a n out := by
  obtain ⟨write,admitted⟩ := send h layout src dst word cash
  cases write with
  | @commit _ _ _ _ post cost need wire logs rep _ _ exec =>
    cases wire
    let f := frame who a n
    have dec : Token.Decodes .transfer (packet a n).input := (packet a n).decodes word
    have complete := Token.MaxGas.transfer (e := context j f) dec (project j 30) src rfl
    have high : ¬Token.MaxGas.reserve < need := by
      intro low
      unfold Token.MaxGas.Complete at complete
      rw [exec,ite_eq_left low] at complete
      exact complete rfl
    have body : localRun j f = (.done false (EVM.write 32 1) (Token.MaxGas.reserve - cost),post) := by
      change EVM.Storage.run (j.ledger.code 30) (packet a n).input (context j f)
        Token.MaxGas.reserve (project j 30) = _
      rw [h.asset.installed,exec,ite_eq_right high]
    let out : Outcome :=
      ⟨patch j 30 post,.returned (EVM.write 32 1),Token.MaxGas.reserve - cost,[]⟩
    have ran : run j f = some out := (of_storage rfl body rfl).1
    have representation : Token.Represents k (project out.pending 30) (nextState z who a n).token := by
      change Token.Represents k (project (patch j 30 post) 30) _
      rw [project_patch]
      exact rep
    exact ⟨out,ran,rfl,admitted,logs,h.lender,h.borrower,
      ⟨h.asset.installed,.call h.asset.valid admitted,representation,h.asset.tracked⟩,
      h.keys,h.idle,h.rep,h.bound⟩

end FormalEVM.Flash.GrantFunding
