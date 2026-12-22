import Hence.DSL.FactoryProperty
import Hence.IR.Auto.Relation

/-! The automatic prover follows branches and derives a frame and word bound per update.
The resulting refinement covers constructor execution and every admitted source step. -/
namespace Hence.DSL.Property
variable {c : Context} {x y : Expr} {i j : Nat} {k : String}
  {us : List Update} {rs : List Rule}

theorem Projects.relation (hx : Projects c x i) (hy : Projects c y j) :
    Projects c (.relation k x y) (c.read (.relation k i j)) := by
  intro v h
  cases a : x.eval c <;> cases b : y.eval c <;> simp [Expr.eval,a,b] at h
  rw [← h,hx _ a,hy _ b]

theorem Writes.relation {eff : Change} {u : Update}
    (hx : Projects {c with responses := []} x i)
    (hy : Projects {c with responses := []} y j)
    (compute : ∀ z, eff.update {c with responses := []} (.relation k i j) = some z → z = u)
    (t : Writes c rs us) : Writes c (⟨[],.write (.relation k x y) eff⟩::rs) (u::us) := by
  apply cons (vs := [u]) _ t
  intro a b ha run hb
  cases ax : x.eval {c with responses := []} <;> cases ay : y.eval {c with responses := []}
  all_goals simp [Frame.step,enabled,Frame.apply,Expr.key,ha,ax,ay] at run
  all_goals repeat' split at run
  all_goals simp only [Option.some.injEq] at run <;> subst b <;> simp_all [Frame.fail,Condition]
  apply compute
  rw [← hx _ ax,← hy _ ay]
  assumption
end Hence.DSL.Property

namespace Hence.IR.Auto.Relation
open DSL DSL.Property

def table (name : String) (s : State) : Table := fun x y => s (.relation name x y)

def IndexedStep (cap : Nat) (name : String) (a b : State) : Prop :=
  ∀ m, Valid cap m (table name a) →
    Valid cap m (table name b) ∨
    ∃ x y, Addr x ∧ Addr y ∧ changed (table name a) (table name b) x y ∧
      let n := table name b x y
      (store cap m x y n = none ↔ Full cap m y n) ∧
      ∀ t, store cap m x y n = some t → Frame m t x y n ∧ Valid cap t (table name b)

/-- Remaining capacity, or every required column already registered. -/
def Covered (cap : Nat) (m : Memory) (b : Table) : Prop :=
  m top < cap ∨ ∀ x y, Addr x → Addr y → b x y ≠ 0 → m (index y) ≠ 0

theorem IndexedStep.available {a b : State} {cap : Nat} {name : String} {m : Memory}
    (step : IndexedStep cap name a b) (prior : Valid cap m (table name a))
    (cover : Covered cap m (table name b)) :
    ∃ t, Valid cap t (table name b) ∧ ∀ k, k ≤ 256 * 2^160 ∨ 2^256 - 2^160 ≤ k → t k = m k := by
  rcases step m prior with done | ⟨x,y,u,v,_,failed,done⟩
  · exact ⟨m,done,fun _ _ => rfl⟩
  cases run : store cap m x y (table name b x y) with
  | none =>
    obtain ⟨full,empty,positive⟩ := failed.mp run
    rcases cover with free | live
    · omega
    · exact False.elim (live x y u v positive empty)
  | some t =>
    obtain ⟨frame,valid⟩ := done t run
    refine ⟨t,valid,?_⟩
    intro k outside
    apply Classical.byContradiction
    intro touched
    have bounds := range _ u v (Nat.le_trans (valid.bound y v) (Nat.le_trans valid.size valid.allowed))
    rcases frame k touched with key | ⟨_,_,key⟩ <;> omega

theorem same {cap : Nat} {name : String} {a b : State} (h : table name b = table name a) :
    IndexedStep cap name a b := by
  intro m v
  exact .inl (h ▸ v)

theorem one {cap : Nat} {name : String} {a b : State} {x y : Nat}
    (u : Addr x) (v : Addr y) (frame : changed (table name a) (table name b) x y)
    (width : table name a x y < 2^256 → table name b x y < 2^256) : IndexedStep cap name a b := by
  intro m h
  have ok := store_refines h u v frame (width (h.width x y u v))
  exact .inr ⟨x,y,u,v,frame,ok.1,fun t done => ⟨store_frame v done,ok.2 t done⟩⟩

def Checked (cap : Nat) (name : String) (m : Method) :=
  ∀ ctx, Addr ctx.sender → m.toSignature.accepts ctx.args = true →
    ∃ us, Writes ctx m.body us ∧ ∀ b, Equations us ctx.read b → IndexedStep cap name ctx.read b

theorem Checked.run {cap : Nat} {name : String} {m : Method} (check : Checked cap name m)
    {c : Context} {rs : List Reply} {p : Plan} {d : Contract} {b : State}
    (sender : Ty.address.fits c.sender = true)
    (run : m.execute c rs = some p) (plan : p.realizes d c.read b) :
    IndexedStep cap name c.read b := by
  unfold Plan.realizes at plan
  cases ok : p.result <;> simp only [ok] at plan
  case failure => exact same (by rw [plan])
  have accepted : m.toSignature.accepts c.args = true := by
    cases h : m.toSignature.accepts c.args
    · simp [Method.execute,h] at run
      obtain ⟨_,rfl⟩ := run; contradiction
    · rfl
  obtain ⟨_,writes,proof⟩ := check c (by simpa [Ty.fits] using sender) accepted
  rw [(Writes.success run ok writes).1] at plan
  exact proof b plan.1

structure Refines (d : Contract) (ctor : Method) (name : String) (cap : Nat) : Prop where
  declared : name ∈ d.relations
  bound : 0 < cap ∧ cap ≤ capacity
  empty : Valid cap (fun _ => 0) (table name DSL.empty)
  creation : ∀ ctx rs p b, Ty.address.fits ctx.sender = true → ctx.read = DSL.empty →
    ctor.execute ctx rs = some p → p.realizes d ctx.read b → IndexedStep cap name DSL.empty b
  step : ∀ method ctx rs o b,
    d.admits method ctx rs o b → IndexedStep cap name ctx.read b

theorem verified {d : Contract} {ctor : Method} {name : String} {cap : Nat}
    (declared : name ∈ d.relations) (bound : 0 < cap ∧ cap ≤ capacity)
    (methods : ∀ m ∈ ctor :: d.methods, Checked cap name m) : Refines d ctor name cap := by
  refine ⟨declared,bound,initial bound.2,?_,?_⟩
  · intro ctx rs p b sender start run plan
    rw [← start]
    exact (methods ctor (by simp)).run sender run plan
  intro method ctx rs o b admitted
  obtain ⟨_,sender,_,admitted⟩ := admitted
  cases lookup : d.method method with
  | none =>
    rw [lookup] at admitted
    exact same (by rw [admitted.2.2])
  | some m =>
    rw [lookup] at admitted
    obtain ⟨p,run,_,plan⟩ := admitted
    exact (methods m (List.mem_cons_of_mem _ (List.mem_of_find?_eq_some lookup))).run sender run plan

def Claim (raw : List Nat) (name : String) (cap : Nat) :=
  ∃ p, Source.Translation raw p ∧ Refines p.contract p.contract.initializer name cap

def FactoryClaim (raw : List Nat) (name : String) (cap : Nat) :=
  ∃ f, Source.Factory.Translation raw f ∧ Refines f.program.contract f.entry name cap

end Hence.IR.Auto.Relation
