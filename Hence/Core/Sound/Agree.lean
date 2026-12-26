import Hence.Core.Sound.Runs

/-! The two certificates of a runtime agree.

`Open.Frames` speaks about paths with any fair answers, `Package.Frames` about
runs of the machine. In worlds without oversized codes the first implies `acts`
and `calls` of the second. `total` does not follow, and it need not: it says what
the frame was about to call when the machine gave up on other code, and in an
open world other code always gives an answer. -/
namespace Hence.Core.Open
open EVM (Bytes Hash modulus)
open World hiding Bytes
open World.Calls World.Execution Storage Sound

section
variable [H : Hash] {P : Package} {asked : List Bytes} {me : Address} {j k entry : State} {p q : Process} {t : Call}
  {a b : Outcome} {f : Frame} {φ : Phase}

/-- A static run changes no account. -/
theorem Runs.still {ms : List Talk} (run : Runs asked entry p a ms) (ro : p.env.readOnly = true) (ok : a.exit.success = true) :
    a.pending.ledger = p.journal.ledger := by
  induction run with
  | @halt entry p e left act =>
    have ok : e.success = true := ok
    rw [close,ite_eq_left ok]
  | next act _ _ ih =>
    have ⟨ro',same⟩ := still_next ro act
    exact (ih ro' ok).trans same
  | @enter entry p t a b _ _ act child _ inner outer =>
    have go := top_enter act
    have ⟨ro',same,after,paused,_⟩ := still_enter ro go
    refine (outer after ok).trans ?_
    change (if b.exit.success then b.pending else t.suspended.journal).ledger = _
    split
    next good => exact (inner ro' good).trans same
    · exact paused

/-- What a callee of the machine answers is fair. -/
theorem Fair.of_run (go : step p = .enter t) (fit : Fit p) (sized : Sized p.journal) (cheap : t.child.gas < f.gas)
    (ran : Execution.run t.entry t.child = some b) (known : ∀ x ∈ hashed t.entry (start t.entry t.child), x ∈ asked)
    (rely : Rely me asked (P.rules asked me) f.gas) (routed : Routed me t.entry t.child) :
    Fair me (P.rules asked me) t b := by
  have ⟨_,run⟩ := Runs.of_eval _ (Nat.lt_succ_self _) (run_eval ran) known
  have sized' := enter_sized go sized
  have fin := run.ending (fit.enter go).start sized'
  refine ⟨fin.gas,fin.size,Nat.le_of_eq (supply_run ran),?_,?_,?_,fun inv => rely cheap routed (fit.enter go) inv known ran,
    fun ro => ?_⟩
  all_goals cases ok : b.exit.success
  · rw [fin.bad ok]; exact .refl _
  · exact (fin.good ok).1.warm
  · rw [fin.bad ok]; exact fun _ h => h
  · exact (fin.good ok).1.stays
  · rw [fin.bad ok]; exact sized'
  · exact (fin.good ok).2
  · rw [fin.bad ok]
  · have same := run.still ro ok
    unfold account blockTime
    rw [same]; rfl

omit H in
theorem talks_next [Hash] {n : Nat} (act : LocalCreate.step p = .next q) : talks (n+1) p = note p q ++ talks n q := by
  rw [talks,act]
  unfold note
  dsimp only
  split
  · rfl
  · cases beginCall p <;> rfl

omit H in
/-- The path up to one of its calls. -/
theorem Path.before [Hash] {vs : List Talk} {v : Talk} (path : Path asked p vs q) (m : v ∈ vs) (e : v.result = .called t b) :
    ∃ ws r, Path asked p ws r ∧ (∀ u ∈ ws, u ∈ vs) ∧ LocalCreate.step r = .enter t := by
  induction path with
  | here => cases m
  | next act asks _ ih =>
    rcases List.mem_append.mp m with m | m
    · exact absurd e (note_plain m)
    · have ⟨ws,r,path,sub,go⟩ := ih m
      exact ⟨_,r,.next act asks path,fun u m => (List.mem_append.mp m).elim (List.mem_append_left _)
        fun m => List.mem_append_right _ (sub u m),go⟩
  | @call p r u c vs act _ ih =>
    rcases List.mem_cons.mp m with same | m
    · subst same; cases e
      exact ⟨[],p,.here _,fun _ m => (nomatch m),act⟩
    · have ⟨ws,r,path,sub,go⟩ := ih m
      exact ⟨_,r,.call act path,fun u m => (List.mem_cons.mp m).elim (· ▸ List.mem_cons_self) fun m =>
        List.mem_cons_of_mem _ (sub u m),go⟩

/-- A finished run is a path with fair answers. -/
theorem Frames.follow (cert : Frames P) (x : Entry P asked me j f φ) (rely : Rely me asked (P.rules asked me) f.gas)
    (n : Nat) : ∀ {p : Process} {vs : List Talk}, Path asked (start j f) vs p → Fairly me (P.rules asked me) vs →
      Fit p → Sized p.journal → p.env.gas ≤ f.gas → LocalCreate.drive j n p = some a →
      (∀ b ∈ (followCreate j n p).asked H, b ∈ asked) → P.Served (vs ++ talks n p) →
      ∃ q e left, Path asked (start j f) (vs ++ talks n p) q ∧ Fairly me (P.rules asked me) (vs ++ talks n p) ∧
        LocalCreate.step q = .halt e left ∧ a = close j q e left := by
  induction n with
  | zero => intro _ _ _ _ _ _ _ done; contradiction
  | succ n ih =>
    intro p vs path fair fit sized low done known served
    rw [LocalCreate.drive] at done
    rw [followCreate,Game.asked_bind,moveCreate_eval] at known
    cases act : LocalCreate.step p with
    | unsupported => rw [act] at done; contradiction
    | halt e left =>
      rw [act] at done; cases done
      rw [talks,act,List.append_nil]
      exact ⟨p,e,left,path,fair,act,rfl⟩
    | next q =>
      rw [act] at done known
      have more : Path asked (start j f) (vs ++ note p q) q := path.trans (by
        have := Path.next act (fun b m => known b (List.mem_append_left _ m)) (.here q)
        rwa [List.append_nil] at this)
      have fair' : Fairly me (P.rules asked me) (vs ++ note p q) := fun v m t b e =>
        (List.mem_append.mp m).elim (fun m => fair v m t b e) fun m => absurd e (note_plain m)
      rw [talks_next act,← List.append_assoc] at served ⊢
      exact ih more fair' (top_fit fit act) (top_sized act sized) (Nat.le_trans (top_gas act) low) done
        (fun b m => known b (List.mem_append_right _ m)) served
    | enter t =>
      rw [act] at done known
      dsimp only at done known
      rw [Game.asked_bind,runGame_eval] at known
      have go := top_enter act
      cases ran : Execution.run t.entry t.child with
      | none => rw [ran] at done; contradiction
      | some b =>
        rw [ran] at done known
        have cheap := child_gas (entered_step go)
        have sub : ∀ x ∈ hashed t.entry (start t.entry t.child), x ∈ asked := fun x m =>
          known x (List.mem_append_right _ (List.mem_append_left _ (by
            unfold runGame; rw [ite_eq_right (by rw [run_native ran]; nofun)]; exact m)))
        have good : Fair me (P.rules asked me) t b := .of_run go fit sized (Nat.lt_of_lt_of_le cheap low) ran sub rely
          (cert.calls x path fair served.left act).1
        have fair' : Fairly me (P.rules asked me) (vs ++ [⟨p,.called t b⟩]) := fun v m u c e =>
          (List.mem_append.mp m).elim (fun m => fair v m u c e) fun m => by
            cases List.mem_singleton.mp m; cases e; exact good
        have less : (resume t b).env.gas < p.env.gas := decrease (entered_step go) (a := b) (metered ran)
        have small : Sized b.pending := good.sized
        rw [talks,act] at served ⊢
        dsimp only at served ⊢
        rw [ran] at served ⊢
        dsimp only at served ⊢
        rw [List.append_cons] at served ⊢
        exact ih (path.trans (.call act (.here _))) fair' (fit.resume go ran) (resume_sized go sized small)
          (by omega) done (fun x m => known x (List.mem_append_right _ (List.mem_append_right _ m))) served

end

theorem Frames.runs {P : Package} (cert : Frames P) [H : Hash] {asked : List Bytes} {me : Address} {j : State} {f : Frame}
    {φ : Phase} {a : Outcome} (x : P.Entry asked me j f φ) (sized : Sized j) (past : Past P asked me (prior me j f))
    (served : P.Served (talks (f.gas+1) (start j f))) (ran : LocalCreate.run j f = some a) : Entry P asked me j f φ ∧ ∃ q e left, Path asked (start j f) (talks (f.gas+1) (start j f)) q ∧
      Fairly me (P.rules asked me) (talks (f.gas+1) (start j f)) ∧ LocalCreate.step q = .halt e left ∧
      a = close j q e left := by
  have entry : Entry P asked me j f φ := ⟨x.own,x.funds,x.native,x.sane,sized,x.tick,x.at_,x.safe,past⟩
  have known := x.known
  have native : ¬ precompile f.codeAt = true := by rw [x.own.2,x.native]; nofun
  rw [LocalCreate.run,ite_eq_right native] at ran
  rw [factoryGame,ite_eq_right native] at known
  exact ⟨entry,cert.follow entry x.rely _ (vs := []) (.here _) (fun _ m => absurd m List.not_mem_nil) x.sane.start sized
    (Nat.le_refl _) ran known served⟩

/-- `Package.Frames.acts`. -/
theorem Frames.old_acts {P : Package} (cert : Frames P) (alone : P.Unaided) [H : Hash] {asked : List Bytes} {me : Address} {j : State}
    {f : Frame} {φ : Phase} {a : Outcome} (x : P.Entry asked me j f φ) (sized : Sized j)
    (past : Past P asked me (prior me j f)) (ran : LocalCreate.run j f = some a) :
    ∃ ψ, P.Acts asked j f φ (talks (f.gas+1) (start j f)) a ψ ∧ P.At asked (account me a.pending) ψ := by
  have served := Package.Served.none alone.2.2 (talks (f.gas+1) (start j f))
  have ⟨entry,q,e,left,path,fair,act,same⟩ := cert.runs x sized past served ran
  have := cert.acts entry path fair served (.alone alone) act
  rwa [← same] at this

/-- `Package.Frames.calls`. -/
theorem Frames.old_calls {P : Package} (cert : Frames P) [H : Hash] {asked : List Bytes} {me : Address} {j : State}
    {f : Frame} {φ : Phase} {a : Outcome} (x : P.Entry asked me j f φ) (sized : Sized j)
    (past : Past P asked me (prior me j f)) (served : P.Served (talks (f.gas+1) (start j f))) (ran : LocalCreate.run j f = some a) :
    Fed f.gas (P.claim f.data) P.spec.caps (P.foreign (talks (f.gas+1) (start j f))) ∧
    ∀ v ∈ talks (f.gas+1) (start j f), ∀ t b, v.result = .called t b →
      Routed me t.entry t.child ∧ ∃ χ, P.At asked (prior me t.entry t.child) χ := by
  have ⟨entry,q,e,left,path,fair,_,_⟩ := cert.runs x sized past served ran
  refine ⟨cert.feeds entry path fair served,fun v m t b e => ?_⟩
  have ⟨ws,r,front,sub,go⟩ := path.before m e
  have ⟨routed,χ,at_,_⟩ := cert.calls entry front (fun u m => fair u (sub u m)) (fun u m => served u (sub u m)) go
  exact ⟨routed,χ,at_⟩

end Hence.Core.Open
