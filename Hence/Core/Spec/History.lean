import Hence.Core.Spec.Property
import Hence.Core.Sound.Time

/-!
From the specification to the deployed contract. A property is proved without
any bytecode. A certificate says that the bytecode follows the specification in
every history. Together they say that the property holds for the deployed
contract, whatever other contracts do.
-/
namespace Hence.Core
open EVM (Bytes Hash modulus)
open World hiding Bytes
open World.Execution Storage Sound

namespace Spec

/-! ### Specifications without assumptions -/

/-- No answer is excluded, so nothing rests on an assumption. -/
def Flow.Free : Flow → Prop
  | .done _ | .fail _ | .stuck => True
  | .call q _ k => (∀ a, q.keeps a = true) ∧ ∀ s a, (k s a).Free

variable {p : Core.Spec} {first : Bool} {c : Ctx} {cs : List Claim}

private theorem lawful_one (args vs : List Nat) : lawful (.lit 1) args vs = true := rfl

theorem Step.free {step : Step} (h : step.assumes = []) (f : Frame) {next : Frame → Flow}
    (rest : ∀ g, (next g).Free) : (step.run p first c f next).Free := by
  have fail (w : Failure) : (Flow.fail w).Free := trivial
  cases step with
  | call target sig es value trust during why =>
    have keeps (a v vs) : ∀ r, (Request.call a v sig vs trust).keeps r = true := by
      intro r
      cases trust with
      | assumed name law =>
        by_cases one : law = .lit 1
        · subst one; cases r <;> simp [Request.keeps,lawful_one]
        · simp [Step.assumes,one] at h
      | _ => cases r <;> rfl
    unfold Step.run; dsimp only
    split
    · split
      · trivial
      · have answer (g : Frame) (r : Reply) : Flow.Free (match r with
            | .returned rs => if accepts sig.outputs rs then next (g.bind rs) else .fail (why.eval p f c [])
            | .failed said => .fail (why.eval p f c said)) := by
          split
          · split
            · exact rest _
            · trivial
          · trivial
        split
        · exact ⟨keeps _ _ _,fun _ r => answer f r⟩
        · split
          · exact ⟨keeps _ _ _,fun s r => answer _ r⟩
          · trivial
          · trivial
    · trivial
  | send target value during why =>
    unfold Step.run; dsimp only
    split
    · split
      · trivial
      · split
        · refine ⟨fun _ => rfl,fun _ r => ?_⟩
          cases r with
          | returned _ => exact rest _
          | failed => trivial
        · split
          · refine ⟨fun _ => rfl,fun _ r => ?_⟩
            cases r with
            | returned _ => exact rest _
            | failed => trivial
          · trivial
          · trivial
    · trivial
  | create name inputs es value why =>
    unfold Step.run; dsimp only
    split
    · split
      · trivial
      · refine ⟨fun _ => rfl,fun _ r => ?_⟩
        dsimp only; split
        · split
          · exact rest _
          · trivial
        · trivial
    · trivial
  | _ =>
    unfold Step.run; dsimp only
    repeat' first | exact rest _ | trivial | split

theorem Body.free {body : Body} (h : body.assumes = []) {back : List Nat → Frame → Flow} {next : Frame → Flow}
    (f : Frame) (b : ∀ vs g, (back vs g).Free) (n : ∀ g, (next g).Free) :
    (body.run p first c f back next).Free := by
  induction body generalizing f back next with
  | stop => exact n f
  | ret es => unfold Body.run; split <;> first | exact b _ _ | trivial
  | step line names s rest ih =>
    simp only [Body.assumes,List.append_eq_nil_iff] at h
    exact Step.free h.1 f fun g => ih h.2 g b n
  | branch line test yes no rest iy inn ir =>
    simp only [Body.assumes,List.append_eq_nil_iff] at h
    have join (g : Frame) := ir h.2 (back := back) (next := next) {g with env := f.env} b n
    unfold Body.run; dsimp only
    split
    · trivial
    · exact inn h.1.2 f b join
    · exact iy h.1.1 f b join
  | inline line names ps args body rest ib ir =>
    simp only [Body.assumes,List.append_eq_nil_iff] at h
    have after (vs : List Nat) (g : Frame) := ir h.2 (back := back) (next := next) {g with env := f.env ++ vs} b n
    unfold Body.run; dsimp only
    split
    · trivial
    · exact ib h.1 _ after (after [])

theorem Method.free {m : Method} (h : m.body.assumes = []) (s : State) (args : List Nat) :
    (m.flow p first s c args).Free := by
  have last (vs : List Nat) (g : Frame) : (finish p first m.outputs vs g).Free := by
    unfold finish; split
    · trivial
    · split <;> trivial
  unfold Method.flow
  split
  · trivial
  · split
    · trivial
    · exact Body.free h _ last (last [])

end Spec

theorem Spec.enter_free {p : Spec} (h : p.assumes = []) (s : Spec.State) (c : Spec.Ctx) (i : Spec.Input) :
    (p.enter s c i).Free := by
  have each : ∀ m ∈ p.creation :: p.methods ++ p.receive.toList, m.body.assumes = [] := by
    intro m mem
    refine List.eq_nil_iff_forall_not_mem.mpr fun a am => ?_
    have : a ∈ p.assumes := List.mem_eraseDups.mpr (List.mem_flatMap.mpr ⟨m,mem,am⟩)
    rw [h] at this; cases this
  cases i with
  | invalid => trivial
  | plain =>
    unfold Spec.enter; dsimp only; split
    · next m e => exact Method.free (each m (by simp [e])) s []
    · trivial
  | method sig args =>
    unfold Spec.enter; dsimp only; split
    · next m e => exact Method.free (each m (by simp [List.mem_of_find?_eq_some e])) s args
    · trivial

namespace Spec
variable {p : Core.Spec} {cs : List Claim}

/-! ### Changes one after another -/

/-- One committed change. Claims about changes hold for it, except those that name exceptions. -/
def Link (p : Core.Spec) (cs : List Claim) (s t : State) : Prop :=
  (Valid p t ∧ Claimed cs t) ∧ (t ≠ s → ∀ c ∈ cs, c.except = [] → c.rule.Keeps s t)

theorem Kept.link {entry : String} {s t : State} (good : Valid p t ∧ Claimed cs t) (h : Kept cs entry s t) :
    Link p cs s t := ⟨good,fun ne c m none => h ne c m (by simp [none])⟩

/-- Every change between two states, in their order, with those of calls that arrive meanwhile. -/
inductive Chain (p : Core.Spec) (cs : List Claim) : State → State → Prop
  | refl (s : State) : Chain p cs s s
  | link {s t u : State} (one : Link p cs s t) (rest : Chain p cs t u) : Chain p cs s u

theorem Chain.trans {s t u : State} (a : Chain p cs s t) (b : Chain p cs t u) : Chain p cs s u := by
  induction a with
  | refl => exact b
  | link one _ ih => exact .link one (ih b)

/-- The last state of a chain is as good as the first. -/
theorem Chain.good {s t : State} (h : Chain p cs s t) (good : Valid p s ∧ Claimed cs s) :
    Valid p t ∧ Claimed cs t := by
  induction h with
  | refl => exact good
  | link one _ ih => exact ih one.1

end Spec

/-! ### Histories -/

variable {P : Package} {me : Address} {cs : List Spec.Claim}

theorem Genuine.real {now : Nat} {c : Spec.Ctx} (h : Genuine me now c) : c.Real where
  sender := h.sender
  self := h.self ▸ me.isLt
  value := h.value
  balance := h.balance
  time := h.time ▸ h.limit
  funds := h.funds

/-- Everything that happens to the state in one transaction, by calls at any depth. -/
theorem Spec.Fulfils.moves (h : P.spec.Fulfils cs) (free : P.spec.assumes = []) {now : Nat} {d : Doors}
    {s t : Spec.State} (moves : P.Moves me now d s t) (good : Spec.Valid P.spec s ∧ Spec.Claimed cs s) :
    Spec.Chain P.spec cs s t := by
  induction moves using Package.Moves.rec (motive_2 := fun g r _ => ∀ entry s, g.Free →
      g.Keeps (fun s => Spec.Valid P.spec s ∧ Spec.Claimed cs s) (Spec.Kept cs entry) s →
      Spec.Chain P.spec cs s r.state) with
  | refl d s => exact .refl s
  | @step d s t r c i real _ flow rest ihf ihr =>
    have enter := h.lasts s c i real.real good.1 good.2
    have open_ := Spec.enter_free free s c i
    have first : Spec.Chain P.spec cs s r.state := by
      refine ihf i.entry s ?_ ?_
      all_goals
        unfold Package.turn
        split
        · assumption
        · unfold Spec.reenter
          split
          · split
            · assumption
            · trivial
          · trivial
    exact first.trans (ihr (first.good good))
  | done r => rename_i entry s _ keeps; exact .link (keeps.2.link keeps.1) (.refl _)
  | shut s' a _ ih => rename_i entry s free keeps; exact ih entry s (free.2 s' a) (keeps s' a (free.1 a))
  | window during a _ ihm ihr =>
    rename_i entry s free keeps
    have meanwhile := ihm keeps.1
    exact .link (keeps.2.1.link keeps.1)
      (meanwhile.trans (ihr entry _ (free.2 _ a) (keeps.2.2 _ a (meanwhile.good keeps.1) (free.1 a))))

/-- What a property says about a contract in the state `s` that started in `s₀`. -/
def Spec.Stands (p : Spec) (cs : List Spec.Claim) (s₀ s : Spec.State) (_now : Nat) : Prop :=
  (Spec.Valid p s ∧ Spec.Claimed cs s) ∧ Spec.Chain p cs s₀ s

theorem Spec.Fulfils.endures [Hash] {asked : List Bytes} (h : P.spec.Fulfils cs) (free : P.spec.assumes = [])
    (txs : List Transaction) {s₀ s : Spec.State} (now : P.spec.Stands cs s₀ s 0)
    (explains : P.Explains asked me txs s) : P.Endures (P.spec.Stands cs s₀) asked me txs s := by
  have next {time : Nat} {s t : Spec.State} (stands : P.spec.Stands cs s₀ s 0)
      (moves : P.Moves me time none s t) : P.spec.Stands cs s₀ t 0 :=
    have chain := h.moves free moves stands.1
    ⟨chain.good stands.1,stands.2.trans chain⟩
  induction txs generalizing s with
  | nil => trivial
  | cons i rest ih =>
    obtain ⟨waits,runs⟩ := explains
    refine ⟨now,waits,fun a ran => ?_⟩
    obtain ⟨t,answers,tail⟩ := runs a ran
    refine ⟨t,answers,next now answers.moves,fun other v m e b called => ?_,ih (next now answers.moves) tail⟩
    obtain ⟨u,moves,at_⟩ := answers.reached other v m e b called
    exact ⟨u,next now moves,at_⟩

/-- A property of the specification holds for the bytecode. `Conforms` is what the certificate
    gives for a creation and the history after it, so its exceptions are those of the
    certificate. The state is the one that the storage of the contract represents. Before and
    after every transaction, and at every call that a transaction to somebody else makes, it
    satisfies the claims, and claims about changes hold for each change since the creation. -/
theorem Spec.Fulfils.deployed [H : Hash] {init : Bytes} {need : Nat} {o : Order} {txs : List Transaction}
    (h : P.spec.Fulfils cs) (free : P.spec.assumes = []) (conforms : P.Conforms init need o txs)
    (ok : o.Lawful)
    (timed : P.Ticks (blockTime o.world) ∧ P.Timed txs) {j : Execution.State}
    (made : birth o (P.initcode init o) = some (.created j)) (lawful : Lawful P.CountsEther o.me txs j) :
    ∃ asked r, ¬ Collides H P.layout.risk asked ∧
      (Abi.create P.spec (ctx (o.entry (P.initcode init o)) (o.frame (P.initcode init o))) o.data).Permits
        [] (.success r) ∧
      P.At asked (account o.me j) (.idle r.state) ∧
      P.Endures (P.spec.Stands cs r.state) asked o.me txs r.state := by
  obtain ⟨asked,b,done,safe,how,_,history⟩ := conforms ok timed.1
  rw [made] at done
  cases done
  cases how with
  | done j r flow logs ready _ =>
    refine ⟨asked,r,safe,flow,ready,h.endures free txs ⟨?_,.refl _⟩ ((history j rfl lawful timed.2).2 _ ready)⟩
    have accounts := o.entry_state (P.initcode init o)
    have all : supply (o.entry (P.initcode init o)).ledger.balance < modulus := by
      refine Nat.lt_of_le_of_lt (Nat.le_of_eq ?_) ok.ether
      exact supply_transfer _ ok.funds
    have genuine : Genuine o.me (blockTime o.world)
        (ctx (o.entry (P.initcode init o)) (o.frame (P.initcode init o))) := by
      refine ⟨rfl,o.sender.isLt,?_,Nat.lt_of_le_of_lt (le_supply _ _) all,?_,
        o.world.ledger.state.timestamp.isLt,transfer_held _ ok.funds⟩
      · exact Nat.lt_of_le_of_lt (Nat.le_trans ok.funds (le_supply _ _)) ok.ether
      · change (o.entry _).ledger.state.timestamp.val = _
        rw [accounts]; rfl
    have ⟨args,_,flow⟩ := Abi.create_done flow
    have keeps := h.starts _ args genuine.real
    have nothing : ∀ f : Spec.Flow, f.after [] = some f := fun f => by cases f <;> rfl
    obtain ⟨g,e,rfl⟩ := flow
    rw [nothing] at e
    rw [Option.some.inj e] at keeps
    exact keeps.1

end Hence.Core
