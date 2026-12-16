import FormalEVM.DSL.Service.Include

/-! Inverting a failed inherited call requires consuming exactly the
    observed sequence. A non-ABI suffix is invalid even when the underlying
    DSL method could return without inspecting another answer. -/
namespace FormalEVM.DSL.Service

private theorem answered {rs : List Answer} {ds : List Reply}
    (h : rs.mapM Answer.reply = some ds) : rs = ds.map Answer.abi := by
  induction rs generalizing ds with
  | nil => cases h; rfl
  | cons r rs ih =>
    cases r <;> cases tail : rs.mapM Answer.reply <;> simp [List.mapM_cons,Answer.reply,tail] at h
    cases h
    rw [ih tail,List.map_cons]

theorem Program.inheritedRevert {p : Program} {a : Ambient} {c : Context}
    {m : Method} {rs : List Reply} {tr : List DSL.Effect} {name : String}
    (valid : p.valid = true) (env : a.Valid) (clean : Ambient.Clean c.read)
    (sender : Ty.address.fits c.sender = true) (inv : p.base.contract.invariant (a.inject c.read))
    (found : p.base.contract.method name = some m) (zero : a.value = 0)
    (model : ∀ extra, m.execute {c with read := a.inject c.read} (rs ++ extra) =
      if extra = [] then some ⟨⟨.failure .empty,tr⟩,[]⟩ else none) :
    ∀ suffix out t, p.admits (.named name) a c (rs.map Answer.abi ++ suffix) out t ↔
      suffix = [] ∧ out = ⟨.failure .empty,tr.map liftEffect⟩ ∧ t = c.read := by
  intro suffix out t
  have exactPrefix (extra : List Reply) :
      p.admits (.named name) a c (rs.map Answer.abi ++ extra.map Answer.abi) out t ↔
        extra = [] ∧ out = ⟨.failure .empty,tr.map liftEffect⟩ ∧ t = c.read := by
    rw [← List.map_append]
    constructor
    · intro h
      have unchanged := Program.failure h (e:=.empty)
      obtain ⟨_,_,_,_,_,_,plan,ran,rfl,_⟩ := h
      rw [base_execute found zero,model] at ran
      split at ran
      · cases ran; exact ⟨by assumption,rfl,unchanged rfl⟩
      contradiction
    · rintro ⟨empty,rfl,rfl⟩
      refine ⟨valid,env,clean,clean,sender,inv,⟨⟨.failure .empty,tr.map liftEffect⟩,[]⟩,?_,rfl,rfl⟩
      rw [base_execute found zero,model,ite_eq_left empty]
      rfl
  constructor
  · intro claim
    obtain ⟨_,_,_,_,_,_,_,run,_⟩ := id claim
    simp only [execute,found,zero,bne_self_eq_false,Bool.false_eq_true,↓reduceIte,
      Option.bind_eq_bind,List.mapM_append] at run
    obtain ⟨_,both,_⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨_,_,right⟩ := Option.bind_eq_some_iff.mp both
    obtain ⟨extra,mapped,_⟩ := Option.bind_eq_some_iff.mp right
    rw [answered mapped,exactPrefix] at claim
    exact ⟨by rw [answered mapped,claim.1]; rfl,claim.2⟩
  · rintro ⟨rfl,result,state⟩
    exact (exactPrefix []).mpr ⟨rfl,result,state⟩

end FormalEVM.DSL.Service
