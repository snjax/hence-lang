import Hence.Core.Theory.Together
import Hence.Core.Theory.Group
import Hence.Core.Theory.Tactic

/-!
Is `gain` true? It counts the transfers that a contract asks for and its token confirms. Here the token is a contract with a
specification of its own, in one history with the contract that asks. Then nothing has to be believed: what the group gains is what
these calls have done to its balances (`Together.gain_is_change`).

This needs a token that does what the names of its methods say (`Transfers`), and a contract that calls no other methods of it. `gain`
knows `transfer` and `transferFrom` only. Tokens that a contract mints or burns are not in it.
-/
namespace Hence.Core.Spec

/-- What a call of this method adds to the balance of `k`, as `gain` counts it. -/
def credit (k : Address) (method : String) (args : List Nat) (r : Reply) : Int :=
  if r.confirms then match method, args with
    | "transfer", [to,n] => if to = k then (n : Int) else 0
    | "transferFrom", [a,b,n] => (if b = k then (n : Int) else 0) - if a = k then (n : Int) else 0
    | _, _ => 0 else 0

/-- How much the calls that `who` picks have changed a quantity of the contract, one after the other. -/
def caused (f : State → Int) (who : Call → Bool) : State → List Call → Int
  | _, [] => 0
  | s, c :: cs => (if who c then f c.result.state - f s else 0) + caused f who c.result.state cs

section
variable {p : Core.Spec} {me : Nat} {f : State → Int} {who : Call → Bool}

theorem caused_append {s t : State} {cs ds : List Call} (h : Run p me s cs t) : caused f who s (cs ++ ds) = caused f who s cs + caused f who t ds := by
  induction h with
  | nil => simp [caused]
  | cons _ _ ih => simp only [List.cons_append,caused,ih]; omega

/-- What some calls and all others have caused is the whole change. -/
theorem caused_all {s t : State} {cs : List Call} (h : Run p me s cs t) : caused f who s cs + caused f (fun c => !who c) s cs = f t - f s := by
  induction h with
  | nil => simp [caused]
  | @cons _ _ c _ _ _ ih => cases e : who c <;> simp [caused,e] <;> omega
end

/-! ### One request -/

/-- `gain` reads the name of a request as the one that is asked reads it. This is true of every name without a bracket. -/
def Request.Named : Request → Prop
  | .call _ _ sig _ _ => sig.plain = sig.name
  | .send .. | .create .. => True

private theorem sum_zero (G : Group) : (G.map fun _ => (0 : Int)).sum = 0 := by induction G <;> simp_all

private theorem sum_one {G : Group} (once : G.Nodup) (a : Address) (n : Int) : (G.map fun k => if a = k then n else 0).sum = if a ∈ G then n else 0 := by
  induction G with
  | nil => rfl
  | cons k G ih =>
    have ⟨no,once⟩ := List.nodup_cons.mp once
    rw [List.map_cons,List.sum_cons,ih once]
    by_cases e : a = k
    · subst e; simp [no]
    · simp [e]

private theorem cast_if {P : Prop} [Decidable P] (n : Nat) : ((if P then n else 0 : Nat) : Int) = if P then (n : Int) else 0 := by split <;> rfl

private theorem sum_sub (G : Group) (f g : Address → Int) : (G.map fun k => f k - g k).sum = (G.map f).sum - (G.map g).sum := by
  induction G with
  | nil => rfl
  | cons k G ih => simp only [List.map_cons,List.sum_cons,ih]; omega

/-- The gain of a group in one request to a token is the sum of what each account gets. -/
theorem Request.gain_credit {G : Group} (once : G.Nodup) {token : Address} (some_ : token ≠ Spec.ether) {q : Request} (to : q.to = some token) (named : q.Named)
    (r : Reply) : Request.gain G token (q,r) = (G.map fun k => credit k q.method q.args r).sum := by
  cases q with
  | create => cases to
  | send => simp [Request.gain,some_,Request.method,Request.args,credit,sum_zero]
  | call a v sig args trust =>
    cases to
    have named : sig.plain = sig.name := named
    have no : ¬ (token = Spec.ether ∧ token ∈ G) := fun h => some_ h.1
    simp only [Request.gain,no,ite_false,true_and,Request.method,Request.args,named,Int.zero_add]
    unfold credit
    by_cases ok : r.confirms = true
    · simp only [ok,ite_true]
      split
      · next e => simp only [e]; rw [sum_one once]
      · next e => simp only [e]; rw [sum_sub,sum_one once,sum_one once,cast_if]
      · next no no' =>
        refine Eq.trans (sum_zero G).symm (congrArg List.sum (List.map_congr_left fun k _ => ?_))
        split
        · next e => exact (no _ _ e rfl).elim
        · next e => exact (no' _ _ _ e rfl).elim
        · rfl
    · simp only [ok,Bool.false_eq_true,ite_false]; exact (sum_zero G).symm

/-- A request to somebody else moves none of these tokens. -/
theorem Request.gain_other {G : Group} {token : Address} (some_ : token ≠ Spec.ether) {q : Request} (to : q.to ≠ some token) (r : Reply) :
    Request.gain G token (q,r) = 0 := by
  cases q with
  | create => unfold Request.gain; split <;> simp_all
  | send => simp [Request.gain,some_]
  | call a => have : a ≠ token := fun e => to (congrArg some e); simp [Request.gain,some_,this]

/-- Who stands twice in a group counts once. -/
theorem gainAlone_once {G : Group} {token : Address} {cs : List Call} : gainAlone G.eraseDups token cs = gainAlone G token cs := by
  have each (x : Request × Reply) : Request.gain G.eraseDups token x = Request.gain G token x := by
    obtain ⟨q,r⟩ := x
    cases q with
    | create => rcases r with _ | _ | ⟨a,_ | _⟩ <;> simp only [Request.gain,List.mem_eraseDups]
    | _ => simp only [Request.gain,List.mem_eraseDups]
  simp only [gainAlone,Entered.gain,moved,List.mem_eraseDups,funext each]

/-! ### The token -/

/-- The methods `used` of a token do to every balance what their names say, except to that of the caller, which pays in a `transfer`.
    An answer `false` moves nothing. -/
def Transfers (p : Core.Spec) [M : Model p] (balance : M.State → Address → Nat) (used : List String) : Prop :=
  ∀ a c m args xs b vs, M.Valid a → M.Valid b → M.Answers a c m args xs b vs → m ∈ used →
    ∀ k, k ≠ c.sender → (balance b k : Int) = balance a k + credit k m args (.returned vs)

theorem Transfers.holding {p : Core.Spec} [M : Model p] {balance : M.State → Address → Nat} {used : List String} (law : Transfers p balance used)
    {G : Group} {a c m args xs b vs} (va : M.Valid a) (vb : M.Valid b) (s : M.Answers a c m args xs b vs) (known : m ∈ used) (out : c.sender ∉ G) :
    (holding G (balance b) : Int) - holding G (balance a) = (G.map fun k => credit k m args (.returned vs)).sum := by
  have each : ∀ k ∈ G, (balance b k : Int) = balance a k + credit k m args (.returned vs) := fun k m => law _ _ _ _ _ _ _ va vb s known k fun e => out (e ▸ m)
  clear out
  unfold Spec.holding
  induction G with
  | nil => rfl
  | cons k G ih =>
    have := ih fun k m => each k (List.mem_cons_of_mem _ m)
    have := each k List.mem_cons_self
    simp only [List.map_cons,List.sum_cons]; omega

variable {ι : Type} [DecidableEq ι] {p : ι → Core.Spec} {me : ι → Nat} {them : List Nat} {busy : List ι} {s t : ι → State} {cs ls : List (ι × Call)}
  [M : ∀ i, Model (p i)]

omit [DecidableEq ι] in
/-- The requests of one call and the calls that they led to. -/
private theorem one_by_one {j : ι} {i₀ : Nat} {balance : (M j).State → Address → Nat} {used : List String} (law : Transfers (p j) balance used) {G : Group}
    (once : G.Nodup) (out : i₀ ∉ G) (some_ : me j ≠ Spec.ether) {xs : List Act} {s t : State} {cs : List Call} (run : Worked (p j) (me j) i₀ xs s cs t)
    (valid : Valid (p j) s) (asks : ∀ x ∈ xs, x.request.method ∈ used ∧ x.request.Named) :
    (xs.map fun x => Request.gain G (me j) x.said).sum = caused (fun s => (holding G (balance ((M j).view s)) : Int)) (·.ctx.sender = i₀) s cs := by
  induction run with
  | nil => rfl
  | @other xs s t c cs fits free _ ih =>
    have more := ih (fits.step valid).1 asks
    simp only [caused]
    rw [more]
    rcases free with e | e <;> simp [e]
  | @asked x xs s t c cs to fits e call _ ih =>
    have ⟨after,_⟩ := fits.step valid
    have ans := fits.answers valid
    have name : c.method = x.request.method := by rw [← Request.input_name,call.input]
    have args : c.input.args = x.request.args := by rw [← call.input]; cases x.request <;> rfl
    rw [name,args] at ans
    have ⟨known,named⟩ := asks x List.mem_cons_self
    have one := law.holding (G := G) ((M j).valid valid) ((M j).valid after) ans known (e ▸ out)
    have more := ih after fun y m => asks y (List.mem_cons_of_mem _ m)
    simp only [List.map_cons,List.sum_cons,caused,e,decide_true,ite_true]
    rw [more,Act.said,call.answer,Request.gain_credit once some_ to named,one]

omit M in
/-- Calls that change nothing cause nothing. -/
private theorem Turns.caused_none {j : ι} {f : State → Int} {who : Call → Bool} (h : Turns p me them busy s cs ls t) (twice : ¬ busy.Nodup) :
    caused f who (s j) (only j cs) = 0 := by
  induction h with
  | nil => rfl
  | cons k c still _ _ _ meanwhile _ _ _ ih ih' =>
    have more : ¬ (k :: _).Nodup := fun h => twice (List.nodup_cons.mp h).2
    have last := ih' twice
    rw [only_append,caused_append (meanwhile.run j),ih more,meanwhile.frozen more]
    rw [meanwhile.frozen more] at last
    by_cases e : j = k
    · subst e
      simp only [ite_true] at last
      rw [only_same]
      rw [(still more).2] at last
      simp only [caused,(still more).2,last]; simp
    · simp only [e,ite_false] at last
      rw [only_other e,last]; rfl

omit [DecidableEq ι] M in
private theorem gain_filter {j : ι} (some_ : me j ≠ Spec.ether) {G : Group} : ∀ xs : List Act,
    ((xs.filter (·.request.to = some (me j))).map fun x => Request.gain G (me j) x.said).sum = (xs.map fun x => Request.gain G (me j) x.said).sum
  | [] => rfl
  | x :: xs => by
    have ih := gain_filter (G := G) some_ xs
    by_cases e : x.request.to = some (me j)
    · simp only [List.filter_cons,e,decide_true,ite_true,List.map_cons,List.sum_cons,ih]
    · simp only [List.filter_cons,e,decide_false,Bool.false_eq_true,ite_false,List.map_cons,List.sum_cons,ih,Act.said,Request.gain_other some_ e,Int.zero_add]

omit [DecidableEq ι] M in
private theorem gainAlone_append {G : Group} {token : Address} (xs ys : List Call) : gainAlone G token (xs ++ ys) = gainAlone G token xs + gainAlone G token ys := by
  simp [gainAlone]

omit [DecidableEq ι] M in
private theorem gainAlone_cons {G : Group} {token : Address} (some_ : token ≠ Spec.ether) (c : Call) (cs : List Call) :
    gainAlone G token (c :: cs) = (c.acts.map fun x => Request.gain G token x.said).sum + gainAlone G token cs := by
  simp [gainAlone,Entered.gain,moved,some_,List.map_map,Function.comp_def]

section
variable {i j : ι} (agree : hearsAll (p i) (p j) = true) (inj : ∀ i j, me i = me j → i = j) (mine : ∀ i, me i ∈ them) {balance : (M j).State → Address → Nat}
  {used : List String} (law : Transfers (p j) balance used) {G : Group} (once : G.Nodup) (out : me i ∉ G) (some_ : me j ≠ Spec.ether)
  {J : State → Prop} (asks : ∀ (s : State) (c : Call), J s → c.Fits (p i) (me i) s → ∀ x ∈ c.acts, x.request.to = some (me j) → x.request.method ∈ used ∧ x.request.Named)
include agree inj mine law once out some_ asks

/-- What one call moves is what its requests have done to the balances meanwhile. -/
private theorem Turns.gain_one {a : State} {c : Call} (known : J a) (fits : c.Fits (p i) (me i) a) (h : Turns p me them (i :: busy) s cs ls t)
    (heard : Matched p them (me i) c ls) (vj : Valid (p j) (s j)) : (c.acts.map fun x => Request.gain G (me j) x.said).sum =
      caused (fun s => (holding G (balance ((M j).view s)) : Int)) (·.ctx.sender = me i) (s j) (only j cs) := by
  rw [← gain_filter some_]
  exact one_by_one law once out some_ (h.heard agree inj mine fits heard) vj fun x m =>
    asks _ _ known fits x (List.mem_filter.mp m).1 (of_decide_eq_true (List.mem_filter.mp m).2)

/-- Views that a contract answers while it waits move nothing. -/
private theorem Turns.gain_waits (h : Turns p me them busy s cs ls t) (waits : i ∈ busy) (vi : J (s i)) (vj : Valid (p j) (s j)) :
    gainAlone G (me j) (only i cs) = 0 := by
  induction h with
  | nil => rfl
  | @cons busy s t _ inner _ _ _ k c still fits _ _ meanwhile _ matched _ ih ih' =>
    have first := ih (List.mem_cons_of_mem _ waits) vi vj
    have vj1 := ((meanwhile.run j).history (M := M j) vj).1
    have vi1 : J (t i) := (meanwhile.waits i (List.mem_cons_of_mem _ waits)).symm ▸ vi
    have go := ih' waits
    rw [only_append,gainAlone_append,first,Int.zero_add]
    by_cases e : i = k
    · subst e
      have twice : ¬ (i :: busy).Nodup := fun h => (List.nodup_cons.mp h).1 waits
      have one := meanwhile.gain_one agree inj mine law once out some_ asks vi fits matched vj
      rw [meanwhile.caused_none twice] at one
      simp only [ite_true] at go
      rw [only_same,gainAlone_cons some_,one,Int.zero_add]
      refine go ((still twice).2 ▸ vi) ?_
      split
      · next e => subst e; rw [(still twice).2]; exact vj
      · exact vj1
    · simp only [e,ite_false] at go
      rw [only_other e]
      refine go vi1 ?_
      split
      · next e => subst e; exact (fits.step vj).1
      · exact vj1

theorem Turns.gain_from (ne : i ≠ j) (keeps : ∀ (s : State) (c : Call), c.Fits (p i) (me i) s → J s → J c.result.state)
    (h : Turns p me them busy s cs ls t) (free : i ∉ busy) (vi : J (s i)) (vj : Valid (p j) (s j)) :
    gainAlone G (me j) (only i cs) = caused (fun s => (holding G (balance ((M j).view s)) : Int)) (·.ctx.sender = me i) (s j) (only j cs) := by
  induction h with
  | nil => rfl
  | @cons busy s t u inner _ rest _ k c _ fits _ caller meanwhile _ matched _ ih ih' =>
    rw [only_append,only_append,caused_append (meanwhile.run j),gainAlone_append]
    by_cases e : k = i
    · subst e
      have after := keeps _ _ fits vi
      have one := meanwhile.gain_one agree inj mine law once out some_ asks vi fits matched vj
      have nj : ¬ j = k := Ne.symm ne
      have go := ih' free
      simp only [ite_true,nj,ite_false] at go
      have go := go after ((meanwhile.run j).history (M := M j) vj).1
      rw [meanwhile.gain_waits agree inj mine law once out some_ asks List.mem_cons_self vi vj,only_same,only_other nj,gainAlone_cons some_,one,go,Int.zero_add]
    · have ni : ¬ i = k := Ne.symm e
      have first := ih (by simp [ni,free]) vi vj
      have vi1 := Run.keeps keeps (meanwhile.run i) vi
      have vj1 := ((meanwhile.run j).history (M := M j) vj).1
      have go := ih' free
      rw [first,only_other ni]
      by_cases f : k = j
      · subst f
        have quiet := meanwhile.waits k List.mem_cons_self
        have other : c.ctx.sender ≠ me i := fun x => by
          obtain ⟨l,m,y⟩ := caller (x ▸ mine i)
          have := inj _ _ (x.symm.trans y)
          subst this
          cases busy with
          | nil => cases m
          | cons b bs => cases m; exact free List.mem_cons_self
        simp only [ni,ite_true,ite_false] at go
        rw [only_same,go vi1 (fits.step vj).1]
        simp [caused,other]
      · have nj : ¬ j = k := Ne.symm f
        simp only [ni,nj,ite_false] at go
        rw [only_other nj,go vi1 vj1]
end

namespace Together
variable [Family p]

/-- **`gain` is what the calls of the contract have done to the balances of the group.** `i` is the contract that asks, and `j` its token.
    What the group moves at the token itself is not in it. -/
theorem gain_is_change (h : Together p) {i j : ι} (ne : i ≠ j) {balance : (M j).State → Address → Nat} {used : List String} (law : Transfers (p j) balance used)
    (some_ : h.me j ≠ Spec.ether) (asks : ∀ a c m xs b, (M i).Valid a → (M i).Valid b → (M i).Step a c m xs b → ∀ x ∈ xs, x.request.to = some (h.me j) →
      x.request.method ∈ used ∧ x.request.Named) (G : Group) (agree : hearsAll (p i) (p j) = true := by hears) :
    (h.life i).gain G (h.me j) =
      caused (fun s => (holding ((h.life i).outside G).eraseDups (balance ((M j).view s)) : Int)) (·.ctx.sender = h.me i) (h.life j).first.state (h.life j).calls := by
  rw [Life.gain_alone_of _ (h.uninterrupted i),paidIn_token some_,Int.sub_zero,← gainAlone_once]
  exact h.turns.elim fun _ turns => turns.gain_from agree (fun _ _ => h.me_inj) h.mem_family law (nodup_eraseDups _) (fun m => (h.life i).not_member G (List.mem_eraseDups.mp m)) some_ (J := Valid (p i))
    (fun s c valid fits x m to => asks _ _ _ _ _ ((M i).valid valid) ((M i).valid (fits.step valid).1) (fits.step valid).2 (x.seen (M i).view) (List.mem_map.mpr ⟨x,m,rfl⟩) to)
    ne (fun _ _ fits valid => (fits.step valid).1) nofun ((h.life i).birth (M := M i)).1 ((h.life j).birth (M := M j)).1

/-- If nobody else calls the token, it is the whole change of the balances. -/
theorem gain_is_all (h : Together p) {i j : ι} (ne : i ≠ j) {balance : (M j).State → Address → Nat} {used : List String} (law : Transfers (p j) balance used)
    (some_ : h.me j ≠ Spec.ether) (asks : ∀ a c m xs b, (M i).Valid a → (M i).Valid b → (M i).Step a c m xs b → ∀ x ∈ xs, x.request.to = some (h.me j) →
      x.request.method ∈ used ∧ x.request.Named) (G : Group) (only_ : ∀ c ∈ (h.life j).calls, c.ctx.sender = h.me i) (agree : hearsAll (p i) (p j) = true := by hears) :
    (holding ((h.life i).outside G).eraseDups (balance (h.life j).now) : Int) = holding ((h.life i).outside G).eraseDups (balance (h.life j).start) + (h.life i).gain G (h.me j) := by
  have all := caused_all (f := fun s => (holding ((h.life i).outside G).eraseDups (balance ((M j).view s)) : Int)) (who := (·.ctx.sender = h.me i)) (h.life j).run
  have none_ : ∀ {cs : List Call} (s : State) (f : State → Int), (∀ c ∈ cs, c.ctx.sender = h.me i) → caused f (fun c => !decide (c.ctx.sender = h.me i)) s cs = 0 := by
    intro cs
    induction cs with
    | nil => intros; rfl
    | cons c cs ih => intro s f a; simp [caused,a c List.mem_cons_self,ih _ f fun d m => a d (List.mem_cons_of_mem _ m)]
  rw [none_ _ _ only_] at all
  rw [h.gain_is_change ne law some_ asks G agree]
  simp only [Life.now,Life.start]; omega

end Together
end Hence.Core.Spec

/-! ### Proofs for a token and for the contract that asks -/
namespace Hence.Core.Spec

/-- A balance that the source leaves open (`?`) follows from the sum: `x` has paid `d`, nobody else has changed, so `k` has got it. -/
theorem Adds.receiver {f g : List Nat → Nat} {n m : Nat} (a : Adds [Ty.address] f n) (b : Adds [Ty.address] g m) (same : m = n) {k x d : Nat}
    (hk : k < 2^160) (hx : x < 2^160) (enough : d ≤ f [x]) (others : ∀ j, ¬ j = k → g [j] = f [j] - if j = x then d else 0) :
    g [k] = f [k] + if x = k then 0 else d := by
  subst same
  have fit {j : Nat} (h : j < 2^160) : keysFit [Ty.address] [j] := keysFit_cons (has_below rfl h) keysFit_nil
  have one : ∀ ks, keysFit [Ty.address] ks → ∃ j, ks = [j] := by
    intro ks h
    match ks, h with
    | [], h => simp [keysFit] at h
    | [j], _ => exact ⟨j,rfl⟩
    | _ :: _ :: _, h => simp [keysFit] at h
  by_cases e : x = k
  · subst e
    have := a.diff b [[x]] (by simp) (by simpa using fit hx) fun ks h no => by
      obtain ⟨j,rfl⟩ := one ks h
      have ne : ¬ j = x := by simpa using no
      simpa [ne] using others j ne
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at this
    simp; omega
  · have := a.diff b [[k],[x]] (by simpa using Ne.symm e) (by simpa using ⟨fit hk,fit hx⟩) fun ks h no => by
      obtain ⟨j,rfl⟩ := one ks h
      have ⟨n1,n2⟩ : ¬ j = k ∧ ¬ j = x := by simpa using no
      simpa [n2] using others j n1
    have paid := others x e
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at this
    simp only [ite_true] at paid
    simp only [e,ite_false]; omega

end Hence.Core.Spec

namespace Hence.Core.Theory
open Lean Meta Elab Tactic

/-- Adds what somebody has got where the source leaves a balance open (`?`). -/
elab "note_receivers" : tactic => do
  let mut g ← getMainGoal
  let facts := (← g.getDecl).lctx.foldl (fun ds d => d :: ds) []
  let sums ← g.withContext do facts.filterM fun d => return (← whnfR (← instantiateMVars d.type)).isAppOf ``Spec.Adds
  for d in facts do
    if !(← instantiateMVars d.type).isForall then continue
    for a in sums do
      for b in sums do
        if a.fvarId == b.fvarId then continue
        let found ← g.withContext <| observing? do
          let t ← mkConstWithFreshMVarLevels ``Spec.Adds.receiver
          let (xs,_,_) ← forallMetaTelescope (← inferType t)
          let last := xs.size - 1
          for (i,e) in [(4,a.toExpr),(5,b.toExpr),(last,d.toExpr)] do
            unless ← isDefEq xs[i]! e do
              unless ← withReducible <| isDefEq (← inferType xs[i]!) (← inferType e) do throwError "no"
              xs[i]!.mvarId!.assign e
          for x in xs do
            let x ← instantiateMVars x
            if x.isMVar && (← isProp (← inferType x)) then
              let rest ← Tactic.run x.mvarId! (evalTactic (← `(tactic| first | assumption | (simp only [List.headD_cons]; omega) | omega)))
              unless rest.isEmpty do throwError "no"
          instantiateMVars (mkAppN t xs)
        if let some e := found then
          if e.hasExprMVar then continue
          let t ← g.withContext do instantiateMVars (← inferType e)
          g := (← g.withContext do g.note `got e (some t.headBeta)).2
  replaceMainGoal [g]

/-- One goal for each way through a method. -/
elab "open_ways" : tactic => do
  let rec go (g : MVarId) : Nat → MetaM (List MVarId)
    | 0 => return [g]
    | n+1 => g.withContext do
      for d in ← getLCtx do
        if d.isImplementationDetail then continue
        let t ← whnfR (← instantiateMVars d.type)
        if t.isAppOf ``Or || t.isAppOf ``And || t.isAppOf ``Exists then
          let ways ← (← g.replaceLocalDeclDefEq d.fvarId t).cases d.fvarId
          return (← ways.toList.mapM fun w => go w.mvarId n).flatten
      return [g]
  replaceMainGoal (← go (← getMainGoal) 200)

/-- Proves `Transfers` for the specification of a token: each method moves what its name says. -/
elab "token_law" : tactic => withGoals <| withMainContext do
  let root ← importOf (← instantiateMVars (← getMainTarget))
  let id := mkIdent root
  evalTactic (← `(tactic| (
    intro a c m args xs b vs $(mkIdent `validA) $(mkIdent `validB) s known k other
    each_step s)))
  let mut says := #[]
  let mut told := []
  for way in ← getGoals do
    let name := match ← way.getTag with | .str _ m => m | _ => "a call"
    unless ← closes way (← `(tactic| (
        open_step $(mkIdent `validA) of $id
        open_step $(mkIdent `validB) of $id
        open_ways
        all_goals
          note_receivers
          simp [Spec.credit, Spec.Reply.confirms] at *
        all_goals first | done | omega | (simp_all; done) | grind))) do
      if told.contains name then continue
      told := name :: told
      says := says.push m!"{name}: could not show that it moves what its name says"
  unless says.isEmpty do throwError "not proved for this token\n{failed says}"
  setGoals []

/-- Proves that a contract calls only these methods, from the requests in each of its steps. -/
elab "asks_law" : tactic => withGoals <| withMainContext do
  evalTactic (← `(tactic| (
    intro a c m xs b _ _ s
    each_step s)))
  let mut says := #[]
  let mut told := []
  for way in ← getGoals do
    let name := match ← way.getTag with | .str _ m => m | _ => "a call"
    unless ← closes way (← `(tactic| (
        simp only [List.mem_cons, List.not_mem_nil, or_false, false_implies, implies_true, forall_eq_or_imp, forall_eq,
          Spec.Request.method, Spec.Request.Named, plain_name]
        try simp))) do
      if told.contains name then continue
      told := name :: told
      says := says.push m!"{name}: calls a method that is not in the list"
  unless says.isEmpty do throwError "not shown\n{failed says}"
  setGoals []

end Hence.Core.Theory
