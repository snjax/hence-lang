import FormalEVM.DSL.Examples.StableComplete

namespace FormalEVM.DSL.Examples.Stable
open StableMath

private def collect (coin : Nat) (amount : Expr) : Rule :=
  ⟨[],.call ⟨.addr coin,Terms.pull,[.sender,.addr 257,amount],.certified "Token",.closed⟩⟩

def seedMethod : Method :=
  let q := Expr.mul (.lit (10^12)) (.arg 0)
  let issued := Expr.mul (.lit 3) q
  {name := "seed", inputs := [.uint], output := .unit, mutability := .nonpayable,
   body := [
     Terms.guard (.eq (.scalar "shares") (.lit 0)),Terms.guard (.lt (.lit 0) (.arg 0)),
     Terms.guard (.ne .sender (.addr 257)), Terms.check q,
     Terms.check (.addr 30),Terms.check q,⟨[],.enterTransient⟩,collect 30 q,Terms.guard (.response 0),
     Terms.check (.addr 40),Terms.check (.arg 0),collect 40 (.arg 0),Terms.guard (.response 1),
     Terms.check (.addr 50),Terms.check (.arg 0),collect 50 (.arg 0),Terms.guard (.response 2),
     ⟨[],.write (Terms.r 30) (.assign q)⟩,⟨[],.write (Terms.r 40) (.assign q)⟩,
     ⟨[],.write (Terms.r 50) (.assign q)⟩,⟨[],.write (.scalar "provider") (.assign .sender)⟩,
     ⟨[],.write (.scalar "shares") (.assign issued)⟩,
     ⟨[],.emit ⟨"Seed",[.address,.uint],[.sender,issued]⟩⟩]}

theorem seed_lookup : Stable.method "seed" = some seedMethod := rfl

def seedPlan (lp lots : Nat) : Plan :=
  let q := 10^12 * lots
  {result := .success 0,
   trace := [.call 30 Terms.pull [lp,257,q] (.certified "Token") .closed (.returned 1),
             .call 40 Terms.pull [lp,257,lots] (.certified "Token") .closed (.returned 1),
             .call 50 Terms.pull [lp,257,lots] (.certified "Token") .closed (.returned 1),
             .log "Seed" [lp,3*q]],
   updates := [.assign (reserve 30) q,.assign (reserve 40) q,.assign (reserve 50) q,
     .assign (.scalar "provider") lp,.assign (.scalar "shares") (3*q)]}

def seedReplies : List Reply := [.returned 1,.returned 1,.returned 1]
def seedRequest (lp lots : Nat) : Context := {args := [lots],sender := lp}

def seeded (lp lots : Nat) : State := fun key =>
  let q := 10^12 * lots
  if reserve 30 = key ∨ reserve 40 = key ∨ reserve 50 = key then q
  else if Key.scalar "provider" = key then lp
  else if Key.scalar "shares" = key then 3*q
  else 0

variable {lp lots : Nat} {out : Outcome} {next : State}

theorem valid_empty : Stable.invariant empty := by
  simp [invariant_iff,Level,Above,empty,lhs,rhs,weight,fourth]

theorem seeded_valid (sender : lp < 2^160) (lots : Nat) : Stable.invariant (seeded lp lots) := by
  simp [invariant_iff,Level,Above,seeded,reserve,sender,balanced]

theorem deploy_iff (sender : lp < 2^160) :
    Stable.initializes lp [] out next ↔ out = {result := .success 0} ∧ next = empty := by
  have addr : Ty.address.fits lp = true := by simp [Ty.fits,sender]
  have exec : Stable.initializer.execute {sender := lp} [] = some {result := .success 0} := rfl
  simp [Contract.initializes,Stable.checked,addr,exec,Plan.realizes,Equations.nil_iff]
  rintro _ rfl
  exact valid_empty

theorem seed_equations (lp lots : Nat) :
    Equations (seedPlan lp lots).updates empty (seeded lp lots) := by
  intro key
  by_cases a : reserve 30 = key
  · subst key; exact ⟨Nat.zero_le _,rfl⟩
  by_cases b : reserve 40 = key
  · subst key; exact ⟨Nat.zero_le _,rfl⟩
  by_cases c : reserve 50 = key
  · subst key; exact ⟨Nat.zero_le _,rfl⟩
  by_cases provider : Key.scalar "provider" = key
  · subst key; exact ⟨Nat.zero_le _,rfl⟩
  by_cases shares : Key.scalar "shares" = key
  · subst key; exact ⟨Nat.zero_le _,rfl⟩
  rw [equation_untouched (by simp [seedPlan,Update.target,a,b,c,provider,shares])]
  simp [Equation.holds,seeded,a,b,c,provider,shares,empty]


set_option maxHeartbeats 450000 in
theorem execute_seed (sender : lp < 2^160) (other : lp ≠ 257)
    (positive : 0 < lots) (fit : 3*(10^12*lots) < 2^256) :
    seedMethod.execute (seedRequest lp lots) seedReplies = some (seedPlan lp lots) := by
  have wire : lots < 2^256 := by omega
  have qty : 10^12*lots < 2^256 := by omega
  simp only [Nat.reducePow] at wire qty fit sender
  simp [seedMethod,collect,Terms.guard,Terms.check,Terms.r,seedRequest,seedReplies,empty,Method.execute,Signature.accepts,
    Ty.fits,wire,qty,fit,List.foldlM,Frame.step,Frame.apply,enabled,Expr.eval,positive,other,
    Frame.interact,wireArgs,Expr.output,sender,Frame.close,Expr.key,Change.update,Method.outputValue,
    underfunded,Equation.underfunded,equation,Update.target,seedPlan,Terms.pull,reserve]

theorem seed_realizes (sender : lp < 2^160) :
    (seedPlan lp lots).realizes Stable empty next ↔ next = seeded lp lots := by
  constructor
  · intro h
    change Equations _ _ _ ∧ _ at h
    exact funext fun key => h.1.agree (seed_equations lp lots) (by simp [seedPlan])
  · rintro rfl
    exact ⟨seed_equations lp lots,seeded_valid sender lots⟩

theorem seed_iff (sender : lp < 2^160) (other : lp ≠ 257)
    (positive : 0 < lots) (fit : 3*(10^12*lots) < 2^256) :
    Stable.admits "seed" (seedRequest lp lots) seedReplies out next ↔
    out = (seedPlan lp lots).toOutcome ∧ next = seeded lp lots := by
  have addr : Ty.address.fits lp = true := by simp [Ty.fits,sender]
  unfold Contract.admits
  rw [seed_lookup]
  simp only [Stable.checked,execute_seed sender other positive fit,Option.some.injEq]
  simp [seedRequest,addr,valid_empty,seed_realizes sender]

set_option maxHeartbeats 1000000 in
theorem seed_required {rs : List Reply} {s : State} {static : Bool} {result : Plan} {n : Nat}
    (exec : seedMethod.execute {args := [lots],sender := lp,read := s,static} rs = some result)
    (returned : result.result = .success n) (sender : lp < 2^160) :
    s (.scalar "shares") = 0 ∧ lp ≠ 257 ∧ 0 < lots ∧ 3*(10^12*lots) < 2^256 ∧
    rs = seedReplies ∧ static = false := by
  have h := Method.required exec returned
  simp [seedMethod,collect,Terms.guard,Terms.check,Terms.r,Required,Signature.accepts,Ty.fits,
    Terms.pull,Expr.eval,wireArgs,Expr.output,sender] at h
  obtain ⟨wire,noShares,nonzero,other,mutable,rest⟩ := h
  simp [wire] at rest
  obtain ⟨bound,_,_,rfl,rfl,_,_,rfl,rfl,_,_,rfl,rfl,_,rfl⟩ := rest
  have qty : 10^12*lots < 2^256 := by
    split at bound
    · assumption
    · contradiction
  have positive := Nat.pos_of_ne_zero nonzero
  subst static
  refine ⟨noShares,other,positive,?_,rfl,rfl⟩
  by_cases fit : 3*(10^12*lots) < 2^256
  · exact fit
  · simp only [Nat.reducePow] at fit qty sender
    simp [seedMethod,collect,Terms.guard,Terms.check,Terms.r,Method.execute,Signature.accepts,
      Ty.fits,wire,qty,fit,List.foldlM,Frame.step,Frame.apply,enabled,Expr.eval,positive,other,
      Frame.interact,wireArgs,Expr.output,sender,Frame.close,Expr.key,Change.update,noShares,
      Terms.pull,Frame.fail] at exec
    cases exec
    contradiction

end FormalEVM.DSL.Examples.Stable
