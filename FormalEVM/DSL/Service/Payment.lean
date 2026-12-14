import FormalEVM.DSL.Service.Guard

namespace FormalEVM.DSL.Service

/-- Value permission follows the same overload resolution as Program.execute. -/
def Program.payable (p : Program) (name : String) : Bool :=
  match p.base.contract.method name with
  | some _ => false
  | none => ((p.method name).map Entry.payable).getD false

variable {p : Program} {name : String} {a : Ambient} {c : Context}
  {rs : List Answer} {o : Outcome} {t : State} {target : Target}

theorem Program.noValue (closed : p.payable name = false) (sent : a.value ≠ 0) :
    p.execute (.named name) a c rs = reject rs := by
  unfold Program.payable at closed
  cases base : p.base.contract.method name with
  | some m => simp [Program.execute,base,sent]
  | none =>
    cases extra : p.method name with
    | none => simp [Program.execute,base,extra]
    | some m =>
      simp [base,extra] at closed
      simp [Program.execute,base,extra,Entry.execute,sent,closed]

theorem Program.refused (ok : p.valid = true) (fit : a.Valid) (clean : Ambient.Clean c.read)
    (sender : Ty.address.fits c.sender = true) (pre : p.base.contract.invariant (a.inject c.read))
    (stop : p.execute target a c rs = reject rs) :
    p.guardedAdmits false false target a c rs o t ↔
      rs = [] ∧ o = ⟨.failure .empty,[]⟩ ∧ t = c.read := by
  change p.admits target a c rs o t ↔ _
  constructor
  · intro yes
    have back := Program.failure yes (e:=.empty)
    obtain ⟨_,_,_,_,_,_,plan,ran,rfl,_⟩ := yes
    rw [stop] at ran
    cases rs with
    | cons => contradiction
    | nil =>
      have eq := Option.some.inj ran
      subst plan
      exact ⟨rfl,rfl,back rfl⟩
  · rintro ⟨rfl,rfl,rfl⟩
    exact ⟨ok,fit,clean,clean,sender,pre,_,stop,rfl,rfl⟩

end FormalEVM.DSL.Service
