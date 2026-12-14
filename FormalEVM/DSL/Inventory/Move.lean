import FormalEVM.DSL.Inventory.Balance

namespace FormalEVM.DSL.Inventory
variable {d : Scheme} {s t : State} {x y name : String}
         {amount caller : Nat} {static : Bool} {out : Outcome}

def deltas (src dst : String) (n : Nat) : List Update :=
  [.debit (.scalar src) n,.credit (.scalar dst) n]

/-- A transfer contributes two deltas to the frame. Conditions precede
    the first attempted write. No reply, event or preceding delta is lost. -/
theorem step (f : Frame) (ctx : Context) (args : ctx.args = [amount]) (x y : String) :
    (shift x y).foldlM (Frame.step ctx) f = some
      (if f.stopped.isSome then f else
       if amount ≤ get ctx.read x then
         if ctx.static then f.fail .staticViolation else
           {f with updates := f.updates ++ deltas x y amount}
       else f.fail) := by
  cases stop : f.stopped with
  | some _ => simp [shift, Frame.step, stop]
  | none =>
    by_cases paid : amount ≤ ctx.read (.scalar x) <;> cases flag : ctx.static <;>
      simp [shift, Frame.step, stop, enabled, Frame.apply, args, Expr.eval, Failure.fromNotice,
        get, paid, flag, Frame.fail, Expr.key, Change.update, deltas]

theorem solve (sep : x ≠ y) (funded : amount ≤ get s x) :
    Equations (deltas x y amount) s t ↔ t = put s x y amount := by
  have ok : Equations (deltas x y amount) s (put s x y amount) := by
    intro k
    by_cases hx : k = .scalar x
    · subst k
      simp [equation, deltas, Equation.holds, Update.target, Ne.symm sep, put, get]
      exact ⟨funded, Nat.sub_add_cancel funded⟩
    by_cases hy : k = .scalar y
    · subst k
      simp [equation, deltas, Equation.holds, Update.target, sep, Ne.symm sep, put, get]
    · simp [equation, deltas, Equation.holds, Update.target, Ne.symm hx, Ne.symm hy, put, hx, hy]
  exact ⟨fun h => funext fun _ => h.agree ok (by simp [deltas]), fun ht => ht.symm ▸ ok⟩

theorem covered (sep : x ≠ y) (funded : amount ≤ get s x) :
    underfunded s (deltas x y amount) = false := by
  simp [underfunded, equation, deltas, Equation.underfunded, Update.target, sep, Ne.symm sep]
  exact funded

theorem execute (s : State) (x y name : String) (caller amount : Nat) (static : Bool)
    (small : amount < 2^256) (sep : x ≠ y) :
    (Entry.mk name (.move x y)).method.execute
      {sender := caller, args := [amount], static, read := s} [] =
    some (if amount ≤ get s x then
      if static then {result := .failure .staticViolation}
      else {result := .success 0, updates := deltas x y amount}
    else {result := .failure .empty}) := by
  unfold Method.execute
  simp only [Entry.method, Signature.accepts, List.length_cons, List.length_nil, List.zip_cons_cons,
    List.zip_nil_left, List.all_cons, List.all_nil, Ty.fits, small, decide_true, beq_self_eq_true,
    Bool.and_true, Bool.not_true, Bool.false_eq_true, ite_false]
  rw [step _ _ (amount := amount) rfl]
  by_cases paid : amount ≤ get s x
  · cases static <;> simp [paid, Frame.fail, Frame.close, covered sep paid,
      Method.outputValue, Expr.output, Expr.eval, Ty.fits]
  · simp [paid, Frame.fail, Frame.close]

theorem move (ok : d.Valid) (h : (⟨name,.move x y⟩ : Entry) ∈ d.methods)
    (sender : caller < 2^160) (inv : Good d s) (arg : amount < 2^256) :
    d.contract.admits name {sender := caller, args := [amount], read := s, static}
      [] out t ↔ out = moveOutcome (get s x) amount static ∧ t = after s x y amount static := by
  obtain ⟨hx,hy,sep⟩ := ok.supported _ h
  have found : d.contract.method name = some (Entry.mk name (.move x y)).method := ok.find h
  unfold Contract.admits
  rw [found, good_iff]
  simp only [ok.typed, Ty.fits, sender, decide_true, inv, true_and, execute _ _ _ _ _ _ _ arg sep,
    Option.some.injEq]
  by_cases paid : amount ≤ get s x
  · have bound := inv.put ok hx hy sep paid
    cases static <;> simp [paid, Plan.realizes, solve sep paid, good_iff, moveOutcome, after,
      eq_comm (a := s)]
    exact fun _ e => e.symm ▸ bound
  · simp [paid, Plan.realizes, moveOutcome, after, eq_comm (a := s)]

theorem read (ok : d.Valid) (h : (⟨name,.read x⟩ : Entry) ∈ d.methods)
    (sender : caller < 2^160) (inv : Good d s) :
    d.contract.admits name {sender := caller, read := s, static} [] out t ↔
    out = readOutcome (get s x) ∧ t = s := by
  have found : d.contract.method name = some (Entry.mk name (.read x)).method := ok.find h
  have bound : s (.scalar x) < 2^256 := inv.fits ok (ok.supported _ h)
  have noWrites : Equations [] s t ↔ t = s :=
    ⟨fun eq => funext fun _ => eq.frame (by simp), fun ht => by
      subst t
      intro k
      simp [equation, Equation.holds]⟩
  unfold Contract.admits
  rw [found, good_iff]
  simp [ok.typed, Ty.fits, sender, inv, Method.execute, Entry.method, Signature.accepts,
    Frame.close, underfunded, Method.outputValue, Expr.output, Expr.eval, bound, Plan.realizes,
    noWrites, good_iff, readOutcome, get]
  exact fun _ e => e.symm ▸ inv

end FormalEVM.DSL.Inventory
