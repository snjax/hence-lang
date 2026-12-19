import FormalEVM.IR.Auto.Remote.Sequence.Core

namespace FormalEVM.IR.Auto.FrameProof.Remote.Sequence
open EVM World World.Execution DSL.Fixed AbiCall
set_option maxHeartbeats 450000
set_option maxRecDepth 10000

variable {σ : Type} {j init : State} {f : World.Frame} {Q : Postcondition σ}
  {p q : Process} {pc d ret : Nat} {xs ws scratch : List Nat} {t : Storage.State} {req : Request}
  {mode : Ack} {target : Address} {a : Outcome} {resume : Reply → DSL.Fixed.Flow (Result σ)}

private theorem restored (k : State) (busy : k.ledger.state.transient f.owner 0 = 1) :
    base (writeTransient k f.owner 0 0) f true = k := by
  have same : (fun a n => if a = f.owner ∧ n = 0 then 1 else
      if a = f.owner ∧ n = 0 then 0 else k.ledger.state.transient a n) =
      k.ledger.state.transient := by
    funext a n
    split
    · next h => rw [h.1,h.2,busy]
    · rfl
  simp only [base,ite_true,writeTransient,same]

theorem rebase {stack : List Nat}
    (h : Point j f true pc stack ws t p) (ready : Ready j f true)
    (ans : Token.Answer p target req mode ret xs scratch a q) :
    let k := (Kind.move mode).after j f a
    let u := project q.journal f.owner
    Ready k f true ∧ k.ledger.code f.codeAt = j.ledger.code f.codeAt ∧ context k f = context j f ∧
      u.current = t.current ∧ Point k f true ret xs (Token.afterWords req scratch a.exit) u q := by
  intro k u
  have intact := ans.intact
  rw [h.owner] at intact
  have anchor : k = writeTransient q.journal f.owner 0 0 := by rw [ans.pending,h.depth];rfl
  have busy : q.journal.ledger.state.transient f.owner 0 = 1 := by
    rw [intact.transient,h.ledger]
    simp [patch,base,writeTransient]
  have clean : base k f true = q.journal := by rw [anchor,restored _ busy]
  have env : q.env = {f with gas := q.env.gas} := by
    have eq := ans.env;rw [h.env] at eq;exact eq
  refine ⟨⟨?_,ready.writable,fun _ => ?_⟩,?_,?_,?_,env,?_,?_,rfl,ans.cpu⟩
  · rw [anchor];simp [writeTransient]
  · rw [anchor]
    change Gate.Screened (q.journal.ledger.code f.owner)
    rw [intact.code,h.ledger]
    exact ready.gated rfl
  · rw [anchor]
    have eq := ans.code.trans h.code
    rw [image,env] at eq
    exact eq
  · rw [anchor]
    change context q.journal f = _
    rw [context,intact.original,h.ledger];rfl
  · change q.journal.ledger.state.current f.owner = _
    rw [intact.persistent,←h.slots];rfl
  · rw [anchor];rfl
  · rw [clean,patch_project]

theorem move (ready : Ready j f true) (journal : t.logs = j.ledger.state.logs) (abi : Token.valid req = true)
    (ok : Token.check mode (j.ledger.code f.codeAt) (jumpdests (j.ledger.code f.codeAt)) pc d ret = true)
    (room : (mode.rest req.target ret xs).length ≤ 1017)
    (policy : resume = Token.resume mode.compat (resume (.returned [1])))
    (cont : ∀ k, Ready k f true → k.ledger.code f.codeAt = j.ledger.code f.codeAt →
      context k f = context j f → ∀ v u, u.current = t.current → u.logs = k.ledger.state.logs →
      At init k f Q ret xs (v::(req.args++scratch)) u (resume (.returned [1]))) :
    At init j f Q pc (Token.stack req mode ret xs) (Token.words req scratch) t (.call req resume) := by
  intro p h _
  change Handles init f Q j p.observations (.call req resume) (eval init p)
  have site : Token.Site p req mode pc d ret xs scratch := ⟨by rw [h.code];exact ok,abi,h.cpu,room⟩
  let target : Address := ⟨req.target,site.bound⟩
  let rest := mode.rest req.target ret xs
  rw [site.execute init]
  split
  · exact .exhausted
  next enough =>
    obtain ⟨locked,gate⟩ := h.protected ready rfl
    have sent : Sent j f p.observations req p target (.move mode) :=
      ⟨rfl,rfl,⟨_,_,_,_,h,journal⟩,locked,Nat.le_of_not_lt enough,_,_,_,_,_,site⟩
    split
    next deep =>
      apply Handles.deep sent (by rw [←h.depth];exact deep)
      have no : mode.allowed .refused = false := rfl
      rw [Ack.settle,no,ite_eq_right (by decide)]
      exact Handles.rejected (p:=declined p target rest) (by rw [policy];rfl) _
    next depth =>
      have fits : p.journal.depth+1 ≤ 1024 := Nat.le_of_not_lt depth
      have paid : fee p target ≤ p.env.gas := Nat.le_of_not_lt enough
      have limit : j.depth+1 ≤ 1024 := by rw [←h.depth];exact fits
      cases ran : run (entry p target) (child p target (calldata req)) with
      | none => exact .unsupported sent limit ran
      | some a =>
        apply Handles.answered sent limit ran
        · rintro ⟨d,strict⟩
          have g : Gate.Installed (p.journal.ledger.code p.env.owner) d := by
            rw [h.owner,h.ledger];exact strict
          rw [←h.owner];exact (guarded g locked ran rest).2
        · let b := finish p target (calldata req) rest a
          change Handles init f Q ((Kind.move mode).after j f a) b.observations (resume (Token.decode a.exit))
            (mode.settle init b ret xs a.exit)
          rw [policy,Token.resume_eq,Ack.settle]
          split
          next yes =>
            split
            · exact .exhausted
            next fund =>
              have ans := site.answer gate locked rfl ⟨paid,fits⟩ ran yes (Nat.le_of_not_lt fund)
              obtain ⟨ready',img,ctx,slots,pt⟩ := rebase h ready ans
              exact cont _ ready' img ctx _ _ slots (by simp [Kind.after,writeTransient,project,ans.pending]) _ pt (by intro h;contradiction)
          · exact Handles.rejected rfl _

end FormalEVM.IR.Auto.FrameProof.Remote.Sequence
