import FormalEVM.DSL.Examples.V1Execution

namespace FormalEVM.DSL.Examples.V1

def seedMethod : Method := (V1.method "seed").getD V1.initializer
theorem seed_lookup : V1.method "seed" = some seedMethod := rfl

def seedPlan (lp a b : Nat) : Plan :=
  {result := .success 0,
   trace := [.call 30 pull [lp,256,a] (.certified "Token") .closed (.returned 1),
             .call 40 pull [lp,256,b] (.certified "Token") .closed (.returned 1),
             .log "Seed" [lp,a,b]],
   updates := [.assign (.field "units" lp) a,.assign (.scalar "shares") a,
     .assign (.scalar "initialB") b,.assign (.scalar "reserveA") a,.assign (.scalar "reserveB") b]}

def seeded (lp a b : Nat) : State :=
  replace (replace (replace (replace (replace empty (.field "units" lp) a)
    (.scalar "shares") a) (.scalar "initialB") b) (.scalar "reserveA") a) (.scalar "reserveB") b

theorem seeded_valid (lp a b : Nat) : V1.invariant (seeded lp a b) := by
  rw [invariant_iff _ .aToB]
  simpa [seeded,replace,Direction.input,Direction.output,FieldTotal] using
    FieldTotal.deploy lp "units" a

theorem valid_empty : V1.invariant empty := by
  rw [invariant_iff _ .aToB]
  exact ⟨FieldTotal.zero "units",Nat.le_refl 0⟩

variable {lp a b : Nat} {out : Outcome} {next : State}

theorem deploy_iff (sender : lp < 2^160) :
    V1.initializes lp [] out next ↔ out = {result := .success 0} ∧ next = empty := by
  have addr : Ty.address.fits lp = true := by simp [Ty.fits,sender]
  have exec : V1.initializer.execute {sender := lp} [] = some {result := .success 0} := rfl
  simp [Contract.initializes,V1.checked,addr,exec,Plan.realizes]
  intro _
  constructor
  · rintro ⟨eq,_⟩
    exact funext fun k => eq.frame (by simp)
  · rintro rfl
    exact ⟨by intro k; simp [equation,Equation.holds],valid_empty⟩

theorem seed_equations (lp a b : Nat) :
    Equations (seedPlan lp a b).updates empty (seeded lp a b) := by
  intro k
  by_cases units : Key.field "units" lp = k
  · subst k
    simp [seedPlan,seeded,replace,equation,Update.target,Equation.holds]
  by_cases shares : Key.scalar "shares" = k
  · subst k
    simp [seedPlan,seeded,replace,equation,Update.target,Equation.holds]
  by_cases initial : Key.scalar "initialB" = k
  · subst k
    simp [seedPlan,seeded,replace,equation,Update.target,Equation.holds]
  by_cases a₀ : Key.scalar "reserveA" = k
  · subst k
    simp [seedPlan,seeded,replace,equation,Update.target,Equation.holds]
  by_cases b₀ : Key.scalar "reserveB" = k
  · subst k
    simp [seedPlan,seeded,replace,equation,Update.target,Equation.holds]
  simp [seedPlan,seeded,replace,equation,Update.target,Equation.holds,units,shares,initial,a₀,b₀]

private theorem pull_def (h) : TokenABI.select "transferFrom" .bool h = pull := rfl

set_option maxHeartbeats 2000000 in
theorem execute_seed (sender : lp < 2^160) (other : lp ≠ 256)
    (fitsA : a < 2^256) (fitsB : b < 2^256) (ha : 0 < a) (hb : 0 < b) :
    seedMethod.execute (request empty lp a b) replies = some (seedPlan lp a b) := by
  simp [seedMethod,Contract.method,V1,guardCalls,request,replies,empty,Method.execute,Signature.accepts,
    Ty.fits,fitsA,fitsB,List.foldlM,Frame.step,Frame.apply,enabled,Expr.eval,ha,hb,other,pull_def,
    Frame.interact,wireArgs,Expr.output,sender,Frame.close,Expr.key,Change.update,Method.outputValue,
    underfunded,Equation.underfunded,equation,Update.target,seedPlan,pull]

theorem seed_iff (sender : lp < 2^160) (other : lp ≠ 256)
    (fitsA : a < 2^256) (fitsB : b < 2^256) (ha : 0 < a) (hb : 0 < b) :
    V1.admits "seed" (request empty lp a b) replies out next ↔
    out = (seedPlan lp a b).toOutcome ∧ next = seeded lp a b := by
  have addr : Ty.address.fits lp = true := by simp [Ty.fits,sender]
  unfold Contract.admits
  rw [seed_lookup]
  simp only [V1.checked,execute_seed sender other fitsA fitsB ha hb,Option.some.injEq]
  simp [request,addr,valid_empty,Plan.realizes,seedPlan]
  intro _
  constructor
  · rintro ⟨eq,_⟩
    exact funext fun k => eq.agree (seed_equations lp a b) (by simp)
  · rintro rfl
    exact ⟨seed_equations lp a b,seeded_valid lp a b⟩

end FormalEVM.DSL.Examples.V1
