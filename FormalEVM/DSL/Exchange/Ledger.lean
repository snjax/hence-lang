import FormalEVM.DSL.Exchange.State
import FormalEVM.DSL.LP.Execution

namespace FormalEVM.DSL.Exchange

variable {s t : State} {caller src dst n : Nat} {static : Bool} {out : Outcome}
  {name : String} {args : List Nat} {v : LP.View}

/-- The inherited methods have identical transition rules. The additional
    invariant on the final state is an explicit proof obligation. -/
theorem inherited (h : Valid s) (present : (ledger.method name).isSome = true) :
    contract.admits name {sender := caller,args,read := s,static} [] out t ↔
      LP.contract.admits name {sender := caller,args,read := s,static} [] out t ∧ Metadata t := by
  rw [Contract.admits_included includes present,Contract.admits_included lpIncludes present,
      invariant_iff,invariant_iff]
  exact ⟨fun ⟨r,⟨a,_⟩,b,c⟩ => ⟨⟨r,a,b⟩,c⟩,
    fun ⟨⟨r,a,b⟩,c⟩ => ⟨r,⟨a,h.metadata⟩,b,c⟩⟩

private theorem preserve (h : Valid s) (r : Outcome × State)
    (same : ∀ k, r.2 (.scalar k) = s (.scalar k)) :
    (out,t) = r ∧ Metadata t ↔ (out,t) = r := by
  refine ⟨And.left,fun eq => ⟨eq,?_⟩⟩
  exact h.metadata.frame (by rw [← eq] at same; exact same)

theorem transfer_iff (h : Valid s) (sender : src < 2^160) (recipient : dst < 2^160)
    (fits : n < 2^256) :
    contract.admits "transfer" {sender := src,args := [dst,n],read := s,static} [] out t ↔
    (out,t) = LP.sendResult s src dst n static := by
  rw [inherited h rfl,LP.transfer_iff h.lp sender recipient fits]
  apply preserve h
  intro k
  unfold LP.sendResult
  split <;> first | rfl | split <;> rfl

theorem approve_iff (h : Valid s) (sender : src < 2^160) (recipient : dst < 2^160)
    (fits : n < 2^256) :
    contract.admits "approve" {sender := src,args := [dst,n],read := s,static} [] out t ↔
    (out,t) = LP.approveResult s src dst n static := by
  rw [inherited h rfl,LP.approve_iff h.lp sender recipient fits]
  apply preserve h
  intro k
  unfold LP.approveResult
  split <;> rfl

theorem transferFrom_iff (h : Valid s) (sender : caller < 2^160)
    (source : src < 2^160) (recipient : dst < 2^160) (fits : n < 2^256) :
    contract.admits "transferFrom" {sender := caller,args := [src,dst,n],read := s,static} [] out t ↔
    (out,t) = LP.spendResult s src dst caller n static := by
  rw [inherited h rfl,LP.transferFrom_iff h.lp sender source recipient fits]
  apply preserve h
  intro k
  unfold LP.spendResult
  repeat' first | rfl | split

/-- The LP model exposes the post-setup constants. Before setup only the
    three metadata getters differ from it. -/
def visible (s : State) (v : LP.View) : Nat :=
  match v with
  | .name | .symbol | .decimals => if token s = 0 then 0 else v.value s
  | _ => v.value s

theorem visible_live (live : token s ≠ 0) (v : LP.View) :
    visible s v = v.value s := by cases v <;> simp [visible,live]

private theorem noWrites (h : Valid s) (sender : caller < 2^160) {m : Method} {n : Nat}
    (lookup : contract.method name = some m)
    (run : m.execute {sender := caller,read := s,static} [] = some {result := .success n}) :
    contract.admits name {sender := caller,read := s,static} [] out t ↔
    out = ⟨.success n,[]⟩ ∧ t = s := by
  have frame : Equations [] s t ↔ t = s := by
    constructor
    · exact fun eq => funext fun k => eq.frame (by simp)
    · rintro rfl k; simp [equation,Equation.holds]
  simp [Contract.admits,valid,Ty.fits,sender,h.pre,lookup,run,Plan.realizes,frame]
  grind [Valid.pre]

private theorem single (h : Valid s) (sender : caller < 2^160) {key : String} {n : Nat}
    (lookup : contract.method name = some (LP.read name [] (.scalar key)))
    (value : s (.scalar key) = n) (fits : n < 2^256) :
    contract.admits name {sender := caller,read := s,static} [] out t ↔
    out = ⟨.success n,[]⟩ ∧ t = s := by
  apply noWrites h sender lookup
  simp [LP.read,Method.execute,Signature.accepts,Frame.close,underfunded,Method.outputValue,
    Expr.output,Expr.eval,Ty.fits,value,fits]

private theorem shared (h : Valid s) (sender : caller < 2^160) (inputs : v.Valid)
    (present : (ledger.method v.method).isSome = true) :
    contract.admits v.method {sender := caller,args := v.args,read := s,static} [] out t ↔
      out = ⟨.success (v.value s),[]⟩ ∧ t = s := by
  rw [inherited h present,LP.view_iff h.lp sender inputs]
  exact ⟨And.left,fun p => ⟨p,p.2.symm ▸ h.metadata⟩⟩

theorem view_iff (h : Valid s) (sender : caller < 2^160) (inputs : v.Valid) :
    contract.admits v.method {sender := caller,args := v.args,read := s,static} [] out t ↔
      out = ⟨.success (visible s v),[]⟩ ∧ t = s := by
  cases v with
  | name =>
    exact single h sender rfl h.metadata.name (by simp only [visible,LP.View.value]; split <;> decide)
  | symbol =>
    exact single h sender rfl h.metadata.symbol (by simp only [visible,LP.View.value]; split <;> decide)
  | decimals =>
    exact single h sender rfl h.metadata.decimals (by simp only [visible,LP.View.value]; split <;> decide)
  | _ => exact shared h sender inputs rfl

theorem view_live_iff (h : Valid s) (sender : caller < 2^160) (inputs : v.Valid)
    (live : token s ≠ 0) :
    contract.admits v.method {sender := caller,args := v.args,read := s,static} [] out t ↔
      out = ⟨.success (v.value s),[]⟩ ∧ t = s := by
  rw [view_iff h sender inputs,visible_live live]

private theorem address_iff (h : Valid s) (sender : caller < 2^160) {key : String}
    (lookup : contract.method name = some (getAddress key)) (fits : s (.scalar key) < 2^160) :
    contract.admits name {sender := caller,read := s,static} [] out t ↔
    out = ⟨.success (s (.scalar key)),[]⟩ ∧ t = s := by
  apply noWrites h sender lookup
  simp [getAddress,Method.execute,Signature.accepts,Frame.close,underfunded,Method.outputValue,
    Expr.output,Expr.eval,Ty.fits,fits]

theorem tokenAddress_iff (h : Valid s) (sender : caller < 2^160) :
    contract.admits "tokenAddress" {sender := caller,read := s,static} [] out t ↔
    out = ⟨.success (token s),[]⟩ ∧ t = s :=
  address_iff h sender rfl h.metadata.token

theorem factoryAddress_iff (h : Valid s) (sender : caller < 2^160) :
    contract.admits "factoryAddress" {sender := caller,read := s,static} [] out t ↔
    out = ⟨.success (factory s),[]⟩ ∧ t = s :=
  address_iff h sender rfl h.metadata.factory

end FormalEVM.DSL.Exchange
