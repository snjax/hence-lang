import FormalEVM.DSL.Service.World

namespace FormalEVM.DSL.Service.Network

variable {net : Network} {o : Origin} {w final : World} {i : Invocation} {r : Answer}
  {p : Program} {effects : List Effect}

theorem Edge.blocked (run : net.Edge o w i r final) (active : i.target ∈ o.locked) :
    r = i.refused ∧ final = w := by
  cases run with
  | refused => exact ⟨rfl,rfl⟩
  | external allowed | localService allowed => exact (allowed.1 active).elim

theorem Edge.static (run : net.Edge o w i r final) (readonly : i.static o.static = true) :
    final = w := by
  cases run with
  | refused => rfl
  | external _ _ _ _ _ ro | localService _ _ _ _ ro => exact ro readonly

private theorem completed (i : Invocation) (xs : List Nat) :
    (i.observe (.success xs)).failed = false := by
  cases i with
  | send => rfl
  | abi =>
    simp only [Invocation.observe]
    split
    · rfl
    cases xs with
    | nil => rfl
    | cons => simp only; split <;> rfl

theorem Edge.rollback (run : net.Edge o w i r final) (failed : r.failed = true) :
    final = w := by
  cases run with
  | refused => rfl
  | external _ _ _ _ rollback => exact rollback failed
  | @localService _ _ _ _ _ out =>
    cases h : out.result with
    | failure => rfl
    | success => rw [h,completed] at failed; contradiction

theorem Trace.isolated (run : net.Trace o w effects final) :
    ∀ addr ∈ o.locked, final.state addr = w.state addr := by
  induction run using Trace.rec
      (motive_1 := fun o w _ _ final _ => ∀ addr ∈ o.locked, final.state addr = w.state addr) with
  | refused => rfl
  | external _ _ _ _ _ _ isolated addr mem => exact isolated addr mem
  | @localService o w i p rs out t after allowed _ _ _ _ ih addr mem =>
    have ne : addr ≠ i.target := fun h => allowed.1 (h ▸ mem)
    have same := ih addr (List.mem_cons_of_mem _ mem)
    change after.state addr = w.state addr at same
    cases h : out.result <;> simp [World.settle,World.install,ne,same]
  | done => exact fun _ _ => rfl
  | log _ ih => exact ih
  | call _ _ edge next => exact fun x h => (next x h).trans (edge x h)

theorem Edge.isolated (run : net.Edge o w i r final) :
    ∀ addr ∈ o.locked, final.state addr = w.state addr :=
  Trace.isolated (.call run .done)

/-- Registered code cannot be replaced by an arbitrary ABI response. The
    child starts after the payment and sees the current world. Its entire
    call tree is checked against the same network and a longer lock stack. -/
theorem Edge.service_iff (linked : net.code i.target = some p) (openCall : o.allowed w i) :
    net.Edge o w i r final ↔
    ∃ rs out t after,
      p.admits (i.select p) (o.ambient w i) (o.context w i) rs out t ∧
      net.Trace (o.child i) (w.pay o.caller i) out.trace after ∧
      r = i.observe out.result ∧ final = World.settle w after i.target t out.result ∧
      (i.static o.static = true → final = w) := by
  constructor
  · intro run
    cases run with
    | refused denied => exact (denied openCall).elim
    | external _ unknown => simp [linked] at unknown
    | localService _ code run nested ro =>
      obtain rfl := Option.some.inj (code.symm.trans linked)
      exact ⟨_,_,_,_,run,nested,rfl,rfl,ro⟩
  · rintro ⟨_,_,_,_,run,nested,rfl,rfl,ro⟩
    exact .localService openCall linked run nested ro

end FormalEVM.DSL.Service.Network
