import FormalEVM.Upgrade.Receipt
import FormalEVM.DSL.Conservation

/-! Source-level equations used to refine the read, configure, and spend
    paths. All limits and counters are ordinary unbounded natural numbers. -/
namespace FormalEVM.Upgrade
open EVM World.Examples.Quota
set_option maxRecDepth 5000

variable {i : Input} {e : Storage.Env} {st : Storage.State} {m : Method}
  {creator : World.Address} {s t : DSL.State} {n a : Nat}

theorem invariant :
    protocol.invariant s ↔ s admin < 2^160 ∧
      (∀ n, n < 2^160 → s (limit n) ≤ 10^24) ∧
      (∀ n, n < 2^160 → s (used n) ≤ s (limit n)) ∧
      1 ≤ s version ∧ s version ≤ 2 := by
  simp [protocol,DSL.Examples.Quota,DSL.Contract.invariant,DSL.Invariant.holdsAt,
    DSL.Expr.eval,DSL.Ty.fits,admin,limit,used,version]
  intro _ _ _ _
  exact Nat.pos_iff_ne_zero.symm

theorem setInvariant (reach : Reachable creator s) (first : s version = 1)
    (cap : n ≤ 10^24) (a : Nat) :
    protocol.invariant (DSL.replace s (limit a) n) := by
  obtain ⟨valid,_,fresh⟩ := history reach
  obtain ⟨_,bounds,_,_⟩ := invariant.mp valid
  simp only [invariant,DSL.replace,limit,used,version,admin] at valid ⊢
  simp only [reduceCtorEq,DSL.Key.field.injEq, true_and, ↓reduceIte,
    show "limit" ≠ "used" by decide, false_and]
  refine ⟨valid.1,?_,?_,valid.2.2.2⟩
  · intro k hk
    split
    · exact cap
    · exact bounds k hk
  · intro k _
    exact Nat.le_trans (Nat.le_of_eq (fresh first k)) (Nat.zero_le _)

theorem spendInvariant (valid : protocol.invariant s)
    (funds : s (used a) + n ≤ s (limit a)) :
    protocol.invariant (DSL.replace s (used a) (s (used a)+n)) := by
  simp only [invariant,DSL.replace,limit,used,version,admin] at valid ⊢
  simp only [reduceCtorEq,DSL.Key.field.injEq, true_and, ↓reduceIte,
    show "used" ≠ "limit" by decide, false_and]
  refine ⟨valid.1,valid.2.1,?_,valid.2.2.2⟩
  intro k hk
  split
  · next h => subst k; exact funds
  · exact valid.2.2.1 _ hk

theorem keyUnique (j k : Cell) : j.key = k.key ↔ j = k := by
  cases j <;> cases k <;>
    simp [Cell.key,admin,version,limit,used,Fin.ext_iff]

theorem Represents.write (rep : Represents st s) (e : Storage.Env) (k : Cell)
    (v : Nat) (fit : v < modulus) :
    Represents (st.store e (slot k).val v) (DSL.replace s k.key v) := by
  refine ⟨rep.valid.store e _ fit,?_⟩
  have ww := words_store st e k ⟨v,fit⟩
  rw [show wordsOf (st.store e (slot k).val v) = _ from ww]
  intro j
  have h := layout.update rep.model k ⟨v,fit⟩ j
  simp only [DSL.replace,keyUnique,show (k = j) = (j = k) from propext eq_comm]
  exact h

theorem FitsAddress (hit : Matches m i) (address : m = .setLimit ∨ m = .available) :
    arg i 0 < 2^160 := by
  have ok := hit.2.2.2
  rcases address with rfl | rfl <;>
    simp [method,header,protocol,DSL.Examples.Quota,args,
      DSL.Signature.accepts, DSL.Ty.fits,List.range_succ] at ok
  · exact ok.1
  · exact ok

theorem lookup (m : Method) : protocol.method (method m).name = some (method m) := by
  cases m <;> rfl

def setPlan (e : Storage.Env) (s : DSL.State) (a n : Nat) : DSL.Plan :=
  if e.caller = s admin ∧ s version = 1 ∧ n ≤ 10^24 then
    if e.static then blocked
    else {result := .success 0,updates := [.assign (limit a) n]}
  else denied

def spendPlan (e : Storage.Env) (s : DSL.State) (n : Nat) : DSL.Plan :=
  if s version = 2 ∧ s (used e.caller) + n ≤ s (limit e.caller) then
    if e.static then blocked
    else {result := .success 0,updates := [.credit (used e.caller) n]}
  else denied

def viewPlan (s : DSL.State) (a : Nat) : DSL.Plan :=
  {result := .success (s (limit a) - s (used a))}

private theorem setCore (s : DSL.State) (e : Storage.Env)
    (ha : a < 2^160) (hn : n < 2^256) :
    (method .setLimit).execute {args := [a,n],sender := e.caller,read := s,static := e.static} [] =
      some (setPlan e s a n) := by
  simp [method,header,protocol,DSL.Examples.Quota,DSL.Method.execute,
    DSL.Signature.accepts,DSL.Ty.fits,ha,hn,
    List.foldlM,DSL.Frame.step,DSL.Frame.apply,DSL.enabled,DSL.Expr.eval,
    DSL.Failure.fromNotice,setPlan,admin,version,limit]
  by_cases auth : e.caller = s (.scalar "admin")
  · by_cases first : s (.scalar "version") = 1
    · by_cases cap : n ≤ 10^24
      · cases e.static <;> simp [auth,first,cap,DSL.Frame.fail,DSL.Frame.close,
          DSL.Expr.key,DSL.Expr.eval,DSL.Change.update,DSL.Method.outputValue,DSL.Expr.output,
          DSL.Ty.fits,DSL.underfunded,DSL.Equation.underfunded,DSL.equation,DSL.Update.target,blocked]
      · simp [auth,first,cap]; rfl
    · simp [auth,first]; rfl
  · simp [auth]; rfl


theorem setExec (s : DSL.State) (e : Storage.Env) (hit : Matches .setLimit i) :
    (method .setLimit).execute (context .setLimit i e s) [] =
      some (setPlan e s (arg i 0) (arg i 1)) :=
  setCore s e (FitsAddress hit (.inl rfl)) (arg_lt i 1)

private theorem spendCore (s : DSL.State) (e : Storage.Env) (hn : n < 2^256) :
    (method .consume).execute {args := [n],sender := e.caller,read := s,static := e.static} [] =
      some (spendPlan e s n) := by
  simp [method,header,protocol,DSL.Examples.Quota,DSL.Method.execute,
    DSL.Signature.accepts,DSL.Ty.fits,hn,
    List.foldlM,DSL.Frame.step,DSL.Frame.apply,DSL.enabled,DSL.Expr.eval,
    DSL.Failure.fromNotice,spendPlan,used,version,limit]
  by_cases second : s (.scalar "version") = 2
  · by_cases funds : s (.field "used" e.caller) + n ≤ s (.field "limit" e.caller)
    · cases e.static <;> simp [second,funds,DSL.Frame.fail,DSL.Frame.close,
          DSL.Expr.key,DSL.Expr.eval,DSL.Change.update,DSL.Method.outputValue,DSL.Expr.output,
          DSL.Ty.fits,DSL.underfunded,DSL.Equation.underfunded,DSL.equation,DSL.Update.target,blocked]
    · simp [second,funds]; rfl
  · simp [second]; rfl


theorem spendExec (s : DSL.State) (e : Storage.Env) (i : Input) :
    (method .consume).execute (context .consume i e s) [] =
      some (spendPlan e s (arg i 0)) :=
  spendCore s e (arg_lt i 0)

private theorem viewCore (valid : protocol.invariant s) (e : Storage.Env) (addr : a < 2^160) :
    (method .available).execute {args := [a],sender := e.caller,read := s,static := e.static} [] =
      some (viewPlan s a) := by
  have lo := (invariant.mp valid).2.2.1 _ addr
  have hi := (invariant.mp valid).2.1 _ addr
  have fit : s (limit a) - s (used a) < 2^256 := by omega
  simp [used,limit] at fit lo
  simp [method,header,protocol,DSL.Examples.Quota,
    DSL.Method.execute,DSL.Signature.accepts,DSL.Ty.fits,addr,
    DSL.Frame.close,DSL.Method.outputValue,DSL.Expr.output,DSL.Expr.eval,
    DSL.underfunded,viewPlan,used,limit,lo,fit]

theorem viewExec (valid : protocol.invariant s) (e : Storage.Env) (hit : Matches .available i) :
    (method .available).execute (context .available i e s) [] =
      some (viewPlan s (arg i 0)) :=
  viewCore valid e (FitsAddress hit (.inr rfl))

theorem admit {p : DSL.Plan} (env : e.Valid) (valid : protocol.invariant s)
    (exec : (method m).execute (context m i e s) [] = some p)
    (post : p.realizes protocol s t) :
    protocol.admits (method m).name (context m i e s) [] p.toOutcome t := by
  refine ⟨DSL.Examples.Quota.checked,by simp [context,DSL.Ty.fits,env.1],valid,?_⟩
  rw [lookup]
  exact ⟨p,exec,rfl,post⟩


theorem setEquations (s : DSL.State) (k : DSL.Key) (v : Nat) :
    DSL.Equations [.assign k v] s (DSL.replace s k v) := by
  intro j
  by_cases h : k = j <;>
    simp [DSL.equation,DSL.Equation.holds,DSL.Update.target,DSL.replace,h]

theorem spendEquations (s : DSL.State) (k : DSL.Key) (v : Nat) :
    DSL.Equations [.credit k v] s (DSL.replace s k (s k + v)) := by
  intro j
  by_cases h : k = j <;>
    simp [DSL.equation,DSL.Equation.holds,DSL.Update.target,DSL.replace,h]

theorem ceiling (a : World.Address) :
    ((2 + ((a.val + a.val) % modulus)) % modulus) = (slot (.ceiling a)).val := by
  have lo := a.isLt
  rw [Nat.mod_eq_of_lt (show a.val+a.val < modulus by unfold modulus; omega),
    Nat.mod_eq_of_lt (show 2 + (a.val+a.val) < modulus by unfold modulus; omega)]
  simp [slot,Nat.two_mul]

theorem spent (a : World.Address) :
    (1 + (slot (.ceiling a)).val) % modulus = (slot (.spent a)).val := by
  have lo := a.isLt
  rw [Nat.mod_eq_of_lt (show 1 + (slot (.ceiling a)).val < modulus by simp [slot,modulus]; omega)]
  simp only [slot]
  omega

theorem availableWord (valid : protocol.invariant s) (a : World.Address) :
    (s (limit a.val) + modulus - s (used a.val)) % modulus =
      s (limit a.val) - s (used a.val) := by
  have hi := (invariant.mp valid).2.1 _ a.isLt
  have lo := (invariant.mp valid).2.2.1 _ a.isLt
  unfold modulus
  rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
  omega

end FormalEVM.Upgrade
