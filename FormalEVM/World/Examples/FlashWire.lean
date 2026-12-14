import FormalEVM.DSL.Examples.Flash
import FormalEVM.World.Examples.Flash

/- The actual DSL call site determines the phase even though the borrower
   provides only an ABI. No borrower behavior is assumed here. -/
namespace FormalEVM.World.Examples.Flash

open Calls Phase

def lender : Address := 256

def principal (a : Address) (n : Nat) : Loan := ⟨lender,a,n,1+n/1000⟩

def onFlash : DSL.Interaction :=
  { target := .arg 0
    method := ⟨"onFlash",[.uint,.uint],.bool,.nonpayable⟩
    args := [.arg 1,.add (.lit 1) (.div (.arg 1) (.lit 1000))]
    dependency := .abi
    policy := .callback ["repay"] "flash" }

def sites : List DSL.Interaction :=
  match DSL.Examples.Flash.method "loan" with
  | none => []
  | some method => method.body.filterMap (fun rule =>
    match rule.clause with
    | .call i => some i
    | _ => none)

/-- The callback occurs precisely once. All other outgoing calls in
    the method have the closed policy. -/
theorem declared : sites[2]? = some onFlash ∧
    sites.filter (fun i => i.policy != .closed) = [onFlash] ∧
    ((DSL.Examples.Flash.method "loan").bind (·.body[6]?)) = some ⟨[],.call onFlash⟩ :=
  by decide +kernel

def calldata (n : Nat) :=
  EVM.write 4 (EVM.methodID "onFlash(uint256,uint256)") ++
  (EVM.write 32 n ++ EVM.write 32 (1+n/1000))

theorem encode {a : Address} {n : Nat} {ctx : DSL.Context}
    (args : ctx.args = [a.val,n]) (fits : n < 2^256) :
    Wire.request Wire.ethereum onFlash ctx = some ⟨a,calldata n,.call 0⟩ := by
  have f : 1 + n/1000 < 2^256 := by omega
  simp [Wire.request, onFlash, DSL.Expr.eval, DSL.wireArgs, DSL.Expr.output, args,
    Wire.arguments, DSL.Ty.fits, a.isLt, fits, f]
  exact congrArg (fun canonical => EVM.write 4 (EVM.methodID canonical) ++
    (EVM.write 32 n ++ EVM.write 32 (1+n/1000))) (show onFlash.method.canonical =
      "onFlash(uint256,uint256)" by decide +kernel)

def gate (l : Loan) (w : Book) : Boundary (Ledger Book) Book Book :=
  ⟨Ledger.state,w,views l,repay⟩

variable {p : Running Book Phase.Event} {t : Ticket Book Phase.Event}
  {a : Address} {n : Nat} {ctx : DSL.Context}

theorem configured (sent : Sent p t onFlash ctx) (host : p.env.owner = lender)
    (rw : p.env.readOnly = false) (args : ctx.args = [a.val,n]) (w : Book) :
    (gate (principal a n) w).config onFlash p.env t.child = phase (principal a n) w := by
  have route := Wire.transport sent.frame
  have dest : t.child.codeAt = a := by
    have target := route.1
    simp [onFlash,DSL.Expr.eval,args] at target
    exact Fin.ext target.symm
  have writable : t.child.readOnly = false := by
    rw [route.2.2.2.2.2.1, rw]
    rfl
  unfold Boundary.config
  rw [host,dest,writable]
  rfl

/-- Any implementation satisfying the observation proof and admitting
    an execution. Total includes revert and out-of-gas. The protected
    ledger and the authorization of every callback are postconditions. -/
theorem guarded (sent : Sent p t onFlash ctx) (host : p.env.owner = lender)
    (rw : p.env.readOnly = false) (args : ctx.args = [a.val,n]) {w : Book}
    (pre : Conserves w p.journal.ledger.state)
    {body : Bytes → Rule (Journal Book) Phase.Event}
    (total : ∃ c, body (t.entry.ledger.code t.child.codeAt) t.entry t.child c)
    (models : ∀ c, body (t.entry.ledger.code t.child.codeAt) t.entry t.child c →
      Models (phase (principal a n) w) (Ledger.state ∘ Journal.ledger) id t.entry t.child c) :
    (∃ out, Step body p out) ∧ ∀ out, Step body p out →
      ∃ q seen, out = .next q ∧ Conserves w q.journal.ledger.state ∧
        q.observations = p.observations ++ seen ∧
        (∀ e ∈ seen, Consistent (phase (principal a n) w) e) ∧
        ∀ u result, (u,.callback result) ∈ seen →
          u.owner = lender ∧ u.sender = a ∧ u.method = "repay" ∧
          u.readOnly = false ∧ result = 1 := by
  let r : Registry (Journal Book) Phase.Event :=
    ⟨fun _ _ _ _ => False, fun _ => [], fun _ _ _ _ => False⟩
  let domain : Domain (Journal Book) := fun j f => j = t.entry ∧ f = t.child
  have evidence : Evidence (Machine.mk (fun j => j.ledger.code) body)
      domain r onFlash.dependency := by
    rintro _ _ ⟨rfl,rfl⟩
    exact total
  have cfg := configured sent host rw args w
  have obligation : Preserves ((gate (principal a n) w).config onFlash p.env t.child)
      (Conserves w) := by rw [cfg]; exact hook _ _
  have h := sent.protected (gate (principal a n) w) evidence trivial ⟨rfl,rfl⟩ pre obligation
    (by rw [cfg]; exact models) (post := fun _ _ => True) (fun _ _ => trivial)
  rw [cfg] at h
  refine ⟨h.1,?_⟩
  intro out step
  obtain ⟨q,seen,eq,_,keep,history,coherent⟩ := h.2 out step
  exact ⟨q,seen,eq,keep,history,coherent,fun _ _ e => authorized (coherent _ e)⟩

end FormalEVM.World.Examples.Flash
