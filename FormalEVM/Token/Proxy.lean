import FormalEVM.Token.ProxyState

namespace FormalEVM.Token.Fixed.Proxy
open World World.Execution Proof.Account.Proxy
set_option maxRecDepth 10000
set_option maxHeartbeats 600000

variable {d : Config} {target : Address} {a b : Version} {keys : Scope} {j : State}
    {z t : Snapshot} {f : Frame} {out : Outcome}

theorem separate {i : EVM.Input} {m : Method} (ok : Decodes m i) :
    EVM.read 4 i.data ≠ selector := by
  change sig i ≠ selector
  rw [ok.1.2.2, ← (binding m).1]
  cases m <;> decide +kernel

/-- The only per-frame storage assumptions are for keys needed by this
    call. The version word is also disjoint from all possible writes. -/
structure Layout (keys : Scope) (f : Frame) : Prop where
  coverage : ∀ j m, Decodes m (Pure.input f) → Covers keys (Pure.input f) (context j f) m
  reserved : ∀ j, ¬ Writable (Pure.input f) (context j f) tag

theorem administrative (hit : EVM.read 4 f.data = selector) : Layout keys f := by
  have none (m : Method) (ok : Decodes m (Pure.input f)) := separate ok hit
  refine ⟨fun _ m ok => False.elim (none m ok),?_⟩
  rintro _ (⟨ok,_⟩|⟨ok,_⟩|⟨ok,_⟩) <;> exact none _ ok

theorem Ready.enter (r : Ready d target a b keys j z) (o : Opening) :
    Ready d target a b keys (o.enter j) z :=
  ⟨r.wide,r.proxy,r.first,r.second,r.native,r.native1,r.native2,
    r.stored.valid,r.stored.rep,r.stored.marker,r.stored.reserved⟩

theorem Ready.publish (r : Ready d target a b keys j z) {st : EVM.Storage.State}
    (stored : Stored (active a b t) keys tag t.active.toNat st t.book) :
    Ready d target a b keys (patch j target st) t := by
  refine ⟨r.wide,r.proxy,r.first,r.second,r.native,r.native1,r.native2,?_⟩
  rw [project_patch]
  exact stored

theorem Ready.selected (r : Ready d f.owner a b keys j z) :
    (message d j f).target = if z.active then d.second else d.first := by
  change Fin.ofNat _ (d.word ((project j f.owner).current tag)) = _
  rw [r.stored.marker,d.link]

theorem Ready.forward (r : Ready d f.owner a b keys j z)
    (atCode : f.codeAt = f.owner) (ordinary : EVM.read 4 f.data ≠ selector)
    (bounded : Fits (executeCode d j f (active a b z).runtime).1) :
    Execution.run j f = some (expectedCode d j f (active a b z).runtime) := by
  refine runCode ordinary (by rw [atCode,r.proxy]) (by rw [atCode,r.native]) ?_ ?_ ?_
  · change j.ledger.code (message d j f).target = _
    rw [r.selected]
    unfold active
    split
    · exact r.second
    · exact r.first
  · change Calls.precompile (message d j f).target = false
    rw [r.selected]
    split
    · exact r.native2
    · exact r.native1
  · have width : d.width = 100 := by simp [Config.width,r.wide]
    generalize (executeCode d j f _).1 = result at bounded ⊢
    cases bounded with
    | exception => exact .exception
    | revert small => exact .revert (by rw [width]; exact small)
    | success small => exact .success (by rw [width]; omega)

def childRun (d : Config) (j : State) (f : Frame) (v : Version) :=
  executeCode d j f v.runtime

def Delegated (d : Config) (j : State) (f : Frame) (v : Version) (keys : Scope)
    (s next : DSL.State) : Prop :=
  Fixed.Response v keys (Pure.input f) (context j f) (grant d j f) (localState j f) s next

theorem Ready.delegate (r : Ready d f.owner a b keys j z) (h : Migration a b)
    (layout : Layout keys f) :
    ∃ next, Delegated d j f (active a b z) keys z.book next ∧
      Fits (childRun d j f (active a b z)).1 ∧
      Stored (active a b z) keys tag z.active.toNat
        (childRun d j f (active a b z)).2 next ∧
      Preserves (Pure.input f) (context j f) (localState j f)
        (childRun d j f (active a b z)).2 := by
  have base : Stored (active a b z) keys tag z.active.toNat (localState j f) z.book :=
    ⟨r.stored.valid,r.stored.rep,r.stored.marker,r.stored.reserved⟩
  have valid : let v := active a b z; Conforms v.spec v.init v.runtime := by
    dsimp only [active]
    split
    · exact h.target
    · exact h.source
  obtain ⟨t,law⟩ := base.dispatch valid (e := context j f) f.sender.isLt
    (layout.coverage j) (grant d j f)
  obtain ⟨fits,stored⟩ := law.persist base (layout.reserved j)
  refine ⟨t,law,fits,stored,?_⟩
  cases law with
  | invalid _ bad =>
    obtain ⟨_,exec⟩ := bad
    unfold childRun executeCode
    rw [exec]
    exact fun _ _ => rfl
  | valid _ _ _ path => exact path.preserves _

end FormalEVM.Token.Fixed.Proxy
