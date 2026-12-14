import FormalEVM.DSL.Examples.TokenCalls

namespace FormalEVM.DSL.Examples.Token

variable {s next : State} {sender : Nat} {isStatic : Bool} {out : Outcome}
  {name : String} {args : List Nat}

theorem Request.covers {m : Method} (found : Token.method name = some m)
    (ok : m.toSignature.accepts args = true) :
    ∃ r : Request, r.name = name ∧ r.args = args := by
  have member : m.toSignature ∈ TokenABI.functions :=
    List.mem_map.mpr ⟨m, List.mem_of_find?_eq_some found, rfl⟩
  have label : m.name = name := by simpa using List.find?_some found
  rw [← label]
  generalize m.toSignature = sig at *
  simp [TokenABI,Standard.TokenABI] at member
  match args with
  | [] =>
    rcases member with e|e|e|e|e|e|e|e|e <;> subst sig <;>
      simp [Signature.accepts] at ok
    · exact ⟨.query .name,rfl,rfl⟩
    · exact ⟨.query .symbol,rfl,rfl⟩
    · exact ⟨.query .decimals,rfl,rfl⟩
    · exact ⟨.query .totalSupply,rfl,rfl⟩
  | [a] =>
    rcases member with e|e|e|e|e|e|e|e|e <;> subst sig <;>
      simp [Signature.accepts,Ty.fits] at ok
    exact ⟨.query (.balanceOf ⟨a,ok⟩),rfl,rfl⟩
  | [a,b] =>
    rcases member with e|e|e|e|e|e|e|e|e <;> subst sig <;>
      simp [Signature.accepts,Ty.fits] at ok
    · exact ⟨.query (.allowance ⟨a,ok.1⟩ ⟨b,ok.2⟩),rfl,rfl⟩
    · exact ⟨.transfer ⟨a,ok.1⟩ ⟨b,ok.2⟩,rfl,rfl⟩
    · exact ⟨.approve ⟨a,ok.1⟩ ⟨b,ok.2⟩,rfl,rfl⟩
  | [a,b,c] =>
    rcases member with e|e|e|e|e|e|e|e|e <;> subst sig <;>
      simp [Signature.accepts,Ty.fits] at ok
    exact ⟨.transferFrom ⟨a,ok.1⟩ ⟨b,ok.2.1⟩ ⟨c,ok.2.2⟩,rfl,rfl⟩
  | _::_::_::_::_ =>
    rcases member with e|e|e|e|e|e|e|e|e <;> subst sig <;>
      simp [Signature.accepts] at ok

/-- Totality and determinism on decoded requests, including every unrecognized
    method and all lists with malformed arity or out-of-domain values. -/
theorem exact_decoded (pre : Token.invariant s) (bounds : Limits s)
    (caller : sender < 2^160) (name : String) (args : List Nat) (isStatic : Bool) :
    ∃ result after, Limits after ∧ ∀ out next,
      Token.admits name {args,sender,read := s,static := isStatic} [] out next ↔
      out = result ∧ next = after := by
  have wire : Ty.address.fits sender = true := by simp [Ty.fits,caller]
  cases found : Token.method name with
  | none =>
    refine ⟨{result := .failure .empty},s,bounds,?_⟩
    simp [Contract.admits,valid,wire,found,pre,eq_comm]
  | some m =>
    cases ok : m.toSignature.accepts args with
    | false =>
      refine ⟨{result := .failure .empty},s,bounds,?_⟩
      simp [Contract.admits,valid,wire,found,pre,Method.execute,ok,Plan.realizes,eq_comm]
    | true =>
      obtain ⟨r,rfl,rfl⟩ := Request.covers found ok
      exact ⟨_,_,r.limits bounds sender isStatic,fun _ _ => r.exact_iff pre bounds caller⟩

inductive Reachable : State → Prop
  | deploy {creator : Nat} {logs : List Effect} {s : State} :
      Token.initializes creator [] {result := .success 0,trace := logs} s → Reachable s
  | call {s : State} {name : String} {args : List Nat} {sender : Nat} {isStatic : Bool} {out : Outcome} {next : State} :
      Reachable s →
      Token.admits name {args,sender,read := s,static := isStatic} [] out next → Reachable next

private theorem preserves (h : Token.admits name
    {args,sender,read := s,static := isStatic} [] out next) : Token.invariant next := by
  obtain ⟨_,_,pre,step⟩ := h
  split at step
  · rw [← step.2.2]
    exact pre
  · obtain ⟨p,_,_,realizes⟩ := step
    unfold Plan.realizes at realizes
    split at realizes
    · rw [← realizes]
      exact pre
    · exact realizes.2

/-- Covers all prefix lengths and all successful and reverted decoded calls. -/
theorem Reachable.valid (reachable : Reachable s) :
    Token.invariant s ∧ Limits s := by
  induction reachable with
  | @deploy creator logs s init =>
    have caller : creator < 2^160 := by simpa [Ty.fits] using init.2.1
    obtain ⟨out,rfl⟩ := (deploy_iff caller).mp init
    refine ⟨?_,Limits.deploy _⟩
    by_cases zero : creator = 0
    · simp [deployPlan,zero] at out
    · rw [invariant_iff,deployed,ite_eq_right zero]
      exact FieldTotal.deploy _ _ _
  | @call s name args sender isStatic out next _ step ih =>
    have caller : sender < 2^160 := by simpa [Ty.fits] using step.2.1
    obtain ⟨result,after,bounds,exactCall⟩ := exact_decoded ih.1 ih.2 caller name args isStatic
    exact ⟨preserves step, ((exactCall out next).mp step).2.symm ▸ bounds⟩

/-- Every ABI-valid or invalid decoded request has exactly one outcome and one
    successor state, starting after any history of admitted calls. -/
theorem total (reachable : Reachable s) (caller : sender < 2^160)
    (name : String) (args : List Nat) (isStatic : Bool) :
    ∃ result after, Reachable after ∧ ∀ out next,
      Token.admits name {args,sender,read := s,static := isStatic} [] out next ↔
      out = result ∧ next = after := by
  obtain ⟨pre,bounds⟩ := reachable.valid
  obtain ⟨result,after,_,step⟩ := exact_decoded pre bounds caller name args isStatic
  exact ⟨result,after,.call reachable ((step result after).mpr ⟨rfl,rfl⟩),step⟩

theorem initial (caller : sender < 2^160) (nz : sender ≠ 0) : Reachable (deployed sender) := by
  apply Reachable.deploy (creator := sender) (logs := [.log "Transfer" [0,sender,supply]])
  rw [deploy_iff caller]
  simp [deployPlan,nz]

/-- In every admitted history a positive allowance implies both endpoints
    are nonzero. This justifies the corresponding specialization. -/
theorem Reachable.positive_allowance (reachable : Reachable s) {i j : Nat}
    (positive : 0 < s (limit i j)) : i ≠ 0 ∧ j ≠ 0 :=
  reachable.valid.2.zero_endpoints positive

end FormalEVM.DSL.Examples.Token
