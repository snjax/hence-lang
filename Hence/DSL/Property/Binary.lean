import Hence.DSL.Pure
import Hence.DSL.BinarySource

namespace Hence.DSL.Property.Binary

abbrev Law := Nat → Nat → Option Nat → Prop

def Fits (v : Option Nat) : Prop := ∀ n, v = some n → n < 2^256

/-- For every legal input the source admits exactly the outcome predicted by
    the law. Rejection and the frame condition are observable too. -/
def Model (c : Contract) (name : String) (law : Law) : Prop :=
  ∀ (x y : Nat), x < 2^256 → y < 2^256 → ∀ ctx : Context, ctx.args = [x,y] →
    Ty.address.fits ctx.sender = true → ∃ v, Fits v ∧ law x y v ∧ ∀ out s,
      c.admits name ctx [] out s ↔ out = Outcome.ofValue v ∧ s = ctx.read

def floorQuotient (x y : Nat) (v : Option Nat) : Prop :=
  if y = 0 then v = none else ∃ q, v = some q ∧ q*y ≤ x ∧ x < y*(q+1)

def betweenInputs (x y : Nat) (v : Option Nat) : Prop :=
  ∃ q, v = some q ∧ min x y ≤ q ∧ q ≤ max x y

def Claim (raw : List Nat) (name : String) (law : Law) : Prop :=
  ∃ c, BinarySource.Translation raw c ∧ Model c name law

theorem Claim.resolve {raw c name law} (claim : Claim raw name law)
    (parsed : BinarySource.Translation raw c) : Model c name law := by
  obtain ⟨d,w,h⟩ := claim
  exact Option.some.inj (w.decoded.symm.trans parsed.decoded) ▸ h

private theorem outputFits (e : Expr) (ctx : Context) : Fits (e.output .uint ctx) := by
  intro n h
  cases value : e.eval ctx <;> simp [Expr.output,Ty.fits,value] at h
  exact h.2 ▸ h.1

/-- Reduce an arbitrary two-input law to a proof over checked arithmetic.
    The kernel checks the original signature, selected expression and body. -/
theorem prove {c : Contract} {name : String} {law : Law} (e : Expr)
    (ok : c.valid = true) (lookup : c.method name = some ⟨⟨name,[.uint,.uint],.uint,.pure⟩,[],e⟩)
    (stateless : c.addresses = [] ∧ c.invariants = [])
    (check : ∀ x y : Nat, x < 2^256 → y < 2^256 → ∀ ctx : Context,
      law x y (e.output .uint {ctx with args := [x,y], responses := []})) :
    Model c name law := by
  intro x y hx hy ctx args sender
  refine ⟨_,?_,?_,fun _ _ => Contract.stateless_pure_iff ok lookup rfl ?_ sender stateless.1 stateless.2⟩
  · exact outputFits e {ctx with responses := []}
  · have hit := check x y hx hy ctx
    rw [← args] at hit
    exact hit
  · simp [Signature.accepts,args,Ty.fits,hx,hy]

end Hence.DSL.Property.Binary
