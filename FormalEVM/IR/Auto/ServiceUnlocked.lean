import FormalEVM.IR.Auto.ServiceFunds
import FormalEVM.IR.Auto.ServiceRoots
import FormalEVM.World.CodeProbe
import FormalEVM.World.CodeDirect

/-! A static gate check for any number of installed providers. Only their
    own images are restricted. Even a caller using DELEGATECALL and TSTORE
    cannot borrow their storage. CALLs back to a provider are allowed. -/
namespace FormalEVM.IR.Auto.ServiceReplay.Unlocked
open World World.Execution World.Calls Proof
attribute [local irreducible] step run

/-- The provider must not delegate its storage. It can clear transient
    cells, including a redundant unlock, but must never set a lock. -/
def image (code : Bytes) : Bool :=
  Funds.noDelegate code && Coverage.Direct.clearOnly code

def check (roots : List Bundle.Item) (j : State) : Bool :=
  roots.all fun d => image d.image && j.ledger.state.transient d.target 0 == 0

variable {a : Address} {j k : State} {f g : Frame} {p q : Process} {t : Call} {o : Outcome}
    {roots network : List Bundle.Item}

theorem of_plan {sender l} (dep : Bundle.Deployed sender l network j)
    (subset : roots ⊆ network) (checked : roots.all (fun d => image d.image) = true) :
    check roots j = true := by
  apply List.all_eq_true.mpr
  intro d mem
  have fresh := dep.fresh (by intro h; have m := subset mem; rw [h] at m; contradiction)
  rw [List.all_eq_true.mp checked d mem,fresh.2.1]
  rfl

private structure Safe (a : Address) (j : State) (f : Frame) : Prop where
  clean : image (j.ledger.code a) = true
  own : f.owner = a → f.codeAt = a

private theorem owner (path : Coverage.Reached (start j f) p) : p.env.owner = f.owner := by
  induction path with
  | start => rfl
  | next _ move ih => exact (Gate.localStep move).owner.trans ih
  | returned _ move _ ih => exact (entered (entered_step move)).owner.trans ih

private theorem Safe.child (safe : Safe a j f) (path : Coverage.Reached (start j f) p)
    (move : step p = .enter t) : Safe a t.entry t.child := by
  refine ⟨by rw [child_code move,path.images]; exact safe.clean,?_⟩
  have dispatch := (entered (entered_step move)).dispatch
  by_cases here : p.env.owner = a
  · have direct := safe.own ((owner path).symm.trans here)
    have regular := Funds.noDelegate.normal (by rw [direct]; exact (Bool.and_eq_true_iff.mp safe.clean).1)
      path move
    cases kind : t.msg.kind <;> rw [kind] at dispatch <;> try contradiction
    · simp only [Frame.child] at dispatch
      split at dispatch <;> try contradiction
      rw [← Option.some.inj dispatch]
      exact id
    · rw [← Option.some.inj dispatch]; exact id
  · exact Gate.route dispatch here

private def Carries (a : Address) (s u : State) : Prop :=
  ∀ key, s.ledger.state.transient a key = 0 → u.ledger.state.transient a key = 0

private theorem Carries.trans {s u v : State} (late : Carries a u v) (early : Carries a s u) :
    Carries a s v := fun key h => late _ (early key h)

private theorem Carries.refl {s : State} : Carries a s s := fun _ => id

private theorem next (safe : Safe a j f) (path : Coverage.Reached (start j f) p)
    (move : step p = .next q) : Carries a p.journal q.journal := by
  by_cases here : a = p.env.owner
  · have clean := (Bool.and_eq_true_iff.mp safe.clean).2
    rw [← safe.own ((here.trans (owner path)).symm)] at clean
    exact (localEffects move).transient (Coverage.Direct.clearOnly.writes clean path) a
  · unfold Carries
    rw [((Gate.localStep move).foreign a here).transient]
    exact fun _ => id

private theorem entry (move : step p = .enter t) : Carries a p.journal t.entry := by
  unfold Carries
  rw [(Gate.entry_frozen (entered (entered_step move)) (Gate.Intact.refl a _).toFrozen).transient]
  exact fun _ => id

private theorem returned (move : step p = .enter t) (o : Outcome)
    (child : Carries a t.entry o.pending) :
    Carries a p.journal (resume t o).journal := by
  change Carries a _ (o.finish t.suspended.journal)
  unfold Attempt.finish
  split
  · exact child.trans (entry move)
  · rw [(entered (entered_step move)).touch]; exact fun _ => id

private theorem conserved (safe : Safe a j f) (ran : run j f = some o) :
    Carries a j o.pending := by
  have tree := (watchRun (protect := fun _ _ _ => True) (by intros; trivial) rfl ran).2.1
  suffices aux : ∀ {s : State} {p : Process} {o : Outcome},
      Watched (fun _ _ _ => True) s p o →
      ∀ {g}, Safe a s g → Coverage.Reached (start s g) p →
      Carries a s p.journal →
      Carries a s o.pending from aux tree safe .start .refl
  intro s p o tree
  induction tree with
  | next move _ ih =>
    intro g safe path eq
    exact ih safe (path.next move) ((next safe path move).trans eq)
  | halt => intro g safe path eq; simp only [close]; split <;> first | exact eq | exact .refl
  | enter move exec _ _ _ child rest =>
    intro g safe path eq
    obtain ⟨_,done⟩ := exec.ran
    exact rest safe (path.returned move (Coverage.Probe.completed exec.supported done))
      ((returned move _ (child (safe.child path move) .start .refl)).trans eq)

private theorem reached (safe : Safe a j f) (path : Coverage.Reached (start j f) p) :
    Carries a j p.journal := by
  induction path with
  | start => exact .refl
  | next before move ih => exact (next safe before move).trans ih
  | returned before move ran ih =>
    exact (returned move _ (conserved (safe.child before move) ran)).trans ih

/-- Even an unfinished execution prefix, including earlier siblings, preserves
    all initially clear transient slots on entry to every descendant. -/
theorem descendant (clean : image (j.ledger.code a) = true) (direct : f.codeAt = f.owner)
    (node : Coverage.Descendant j f k g) :
    ∀ key, j.ledger.state.transient a key = 0 → k.ledger.state.transient a key = 0 := by
  suffices Safe a k g ∧ Carries a j k from this.2
  induction node with
  | root => exact ⟨⟨clean,fun here => direct.trans here⟩,.refl⟩
  | enter _ path move ih =>
    exact ⟨ih.1.child path move,(entry move).trans ((reached ih.1 path).trans ih.2)⟩

private theorem before (i : Request) (fresh : j.ledger.state.transient a 0 = 0) :
    (i.before j).ledger.state.transient a 0 = 0 := by
  change (i.enter j).ledger.state.transient a 0 = 0
  unfold Invocation.enter
  split <;> first | exact fresh | rfl

private theorem credit (i : Request) (fresh : j.ledger.state.transient a 0 = 0) :
    (i.credit j).ledger.state.transient a 0 = 0 := by
  unfold Request.credit Ledger.transfer
  dsimp only
  split <;> exact before i fresh

private theorem settle {i : Request} (clean : image (j.ledger.code a) = true)
    (fresh : j.ledger.state.transient a 0 = 0) (direct : i.frame.codeAt = i.frame.owner)
    (ran : run (i.credit j) i.frame = some o) :
    (i.settle j o).ledger.state.transient a 0 = 0 := by
  have safe : Safe a (i.credit j) i.frame :=
    ⟨by rw [i.images]; exact clean, fun h => direct.trans h⟩
  simp only [Request.settle, Attempt.finish]
  split
  · split
    · exact conserved safe ran 0 (credit i fresh)
    · exact before i fresh
  · exact before i fresh

/-- Prove the optional gate precondition for all protected entries, including
    reverted and discarded ones. The calling policy can remain arbitrary. -/
theorem inputs {guarded : Bool} {xs : List Request} {allowed policy : Domain}
    (installed : Bundle.Installed network j) (subset : roots ⊆ network)
    (pass : guarded = false → check roots j = true)
    (fit : ServiceRoots.Admits network allowed policy j xs) :
    ServiceRoots.Admits network (fun u f => guarded = false → ∀ ⦃v g⦄,
      Coverage.Descendant u f v g → g.owner ∈ Bundle.sites roots → ¬ Gate.locked v g.owner)
      policy j xs := by
  induction xs generalizing j with
  | nil => trivial
  | cons i rest ih =>
    obtain ⟨pay,own,direct,_,ok,more⟩ := fit
    refine ⟨pay,own,direct,?_,ok,fun o ran =>
      ih (installed.of_code (Request.installed ran)) ?_ (more o ran)⟩
    · intro off v g node mem
      obtain ⟨d,member,here⟩ := List.mem_map.mp mem
      obtain ⟨clean,fresh⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp (pass off) d member)
      rw [← here]
      have clear : image ((i.credit j).ledger.code d.target) = true := by
        rw [i.images,installed d (subset member)]; exact clean
      unfold Gate.locked
      rw [descendant clear direct node 0 (credit i (beq_iff_eq.mp fresh))]
      simp
    · intro off
      apply List.all_eq_true.mpr
      intro d member
      obtain ⟨clean,fresh⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp (pass off) d member)
      exact Bool.and_eq_true_iff.mpr ⟨clean,beq_iff_eq.mpr
        (settle (by rw [installed d (subset member)]; exact clean) (beq_iff_eq.mp fresh) direct ran)⟩

end FormalEVM.IR.Auto.ServiceReplay.Unlocked
