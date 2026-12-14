import FormalEVM.IR.Auto.Deploy
import FormalEVM.World.ExecutionStorage
import FormalEVM.Proof.OracleABI

/-! Lift a verified scalar view into a World frame. The bridge uses the actual
storage interpreter, including every low-gas and revert outcome. -/
namespace FormalEVM.Proof.ViewRouter.Peer
open World World.Execution
open OracleClient (decode)
open IR.Auto (Good Runtime Named Settles Layout)
set_option maxHeartbeats 600000

variable {d : DSL.Contract} {l : Layout} {c : Bytes} {m : DSL.Method}
  {j : State} {f : Frame} {s t : EVM.Storage.State} {i : EVM.Input} {e : EVM.Storage.Env}

private theorem outputFits {ct : DSL.Context} {n : Nat} {trace st}
    (found : d.method m.name = some m) (word : m.output = .uint)
    (admitted : d.admits m.name ct [] ⟨.success n,trace⟩ st) :
    DSL.Ty.uint.fits n = true := by
  have core := admitted.2.2.2
  rw [found] at core
  obtain ⟨p,exec,out,_⟩ := core
  simp only [DSL.Method.execute, List.isEmpty_nil] at exec
  split at exec
  · simp at exec
    subst p
    cases out
  · cases fold : m.body.foldlM (DSL.Frame.step ct) {pending := []} with
    | none => simp [fold] at exec
    | some u =>
      simp [fold] at exec
      obtain ⟨_,rfl⟩ := exec
      have val := congrArg DSL.Outcome.result out
      change DSL.Result.success n = (u.close m ct).result at val
      simp only [DSL.Frame.close,DSL.Method.outputValue,DSL.Expr.output,word] at val
      cases h : u.stopped <;> simp [h] at val
      split at val
      · contradiction
      · split at val
        next x hx =>
          have hn : n = x := by injection val
          subst x
          simp only [Option.bind_eq_some_iff] at hx
          obtain ⟨v,_,hv⟩ := hx
          split at hv
          · cases hv; assumption
          · contradiction
        · contradiction

private inductive Matches (r : DSL.Result) : EVM.Result → Prop
  | exception : Matches r .exception
  | reverted (data : Bytes) (gas : Nat) : Matches r (.done true data gas)
  | returned (n : Nat) (gas : Nat) (eq : r = .success n) (fit : DSL.Ty.uint.fits n = true) :
    Matches r (.done false (EVM.write 32 n) gas)

private theorem done {r : DSL.Result} {rev : Bool} {data : Bytes} {cap : Nat}
    (ok : IR.Finished c i e s cap rev data t)
    (response : rev = false → ∃ v, r = .success v ∧ DSL.Ty.uint.fits v = true ∧ data = EVM.write 32 v)
    (gas : Nat) : Matches r (EVM.Storage.run c i e gas s).1 := by
  obtain ⟨cost,need,_,_,eq⟩ := ok
  have ran : EVM.Storage.run c i e gas s = _ := eq gas
  rw [ran]
  split
  · exact .exception
  · cases rev with
    | true => exact .reverted _ _
    | false =>
      obtain ⟨v,rfl,fit,rfl⟩ := response rfl
      exact .returned _ _ rfl fit

private theorem matchResult {r : DSL.Result} {entries trace}
    (found : d.method m.name = some m) (word : m.output = .uint)
    (admitted : d.admits m.name (IR.Auto.context l s e m i) [] ⟨r,trace⟩ (IR.Auto.state l t))
    (ok : Settles c i e s m r t d.errors entries)
    (gas : Nat) : Matches r (EVM.Storage.run c i e gas s).1 := by
  cases r with
  | success v =>
    obtain ⟨_,_,_,run⟩ := ok
    exact done run (fun _ => ⟨v,rfl,outputFits found word admitted,by simp [IR.Auto.response,word]⟩) _
  | failure err =>
    cases err with
    | staticViolation =>
      rw [ok.2.2 gas]
      exact .exception
    | empty =>
      obtain ⟨_,_,run⟩ := ok
      exact done run (by simp) _
    | typed =>
      obtain ⟨_,_,_,_,_,run⟩ := ok
      exact done run (by simp) _

/-- The decoded reply corresponds to a successful execution of the peer's
actual method. The context contains the sender of the nested frame. -/
def Reply (d : DSL.Contract) (l : Layout) (name : String) (j : State) (f : Frame)
    (args : List Nat) (v : Nat) : Prop :=
  ∃ trace t, d.admits name
    {read := IR.Auto.state l (project j f.owner), sender := f.sender.val,
      static := f.readOnly, args} [] ⟨.success v,trace⟩ (IR.Auto.state l t) ∧
    Good d l t ∧ (f.readOnly = true → t.current = (project j f.owner).current)

structure Resolved (d : DSL.Contract) (l : Layout) (c : Bytes) (m : DSL.Method)
    (j : State) (f : Frame) : Prop where
  named : Named d l c m (Pure.input f) (context j f) (project j f.owner)
  exact : run j f = observe j f.owner (localRun j f)
  child : ∃ b, run j f = some b ∧ b.observed = [] ∧
    ∀ n, decode b.exit = .returned n →
      Reply d l m.name j f (IR.StaticABI.args m (Pure.input f)) n

theorem resolve (rt : Runtime d l c)
    (native : Calls.precompile f.codeAt = false) (loaded : j.ledger.code f.codeAt = c)
    (env : (context j f).Valid) (good : Good d l (project j f.owner))
    (found : d.method m.name = some m) (word : m.output = .uint)
    (dec : IR.StaticABI.Decodes m (Pure.input f)) :
    Resolved d l c m j f := by
  have mem : m ∈ d.methods := List.mem_of_find?_eq_some found
  rcases rt (Pure.input f) _ _ env good with denied | ⟨k,_,_,unique,named⟩
  · exact (denied.1 m mem dec).elim
  have same : k = m := unique m mem dec
  subst k
  obtain ⟨r,t,trace,entries,adm,post,settled,_,_⟩ := id named
  have h : Matches r (localRun j f).1 := by
    unfold localRun
    rw [loaded]
    exact matchResult found word adm settled _
  have valid : (localRun j f).1 ≠ .unsupported := by
    intro nope
    rw [nope] at h
    cases h
  have eq := run_storage native valid
  refine ⟨named,eq,?_⟩
  rw [eq]
  unfold observe
  generalize (localRun j f).1 = res at h ⊢
  cases h with
  | exception => exact ⟨_,rfl,rfl,fun _ h => DSL.Reply.noConfusion (show DSL.Reply.reverted = _ from h)⟩
  | reverted => exact ⟨_,rfl,rfl,fun _ h => DSL.Reply.noConfusion (show DSL.Reply.reverted = _ from h)⟩
  | returned n g eq fit =>
    refine ⟨_,rfl,rfl,?_⟩
    intro v output
    have wire := Wire.decode_word (t := .uint) (by decide) fit []
    rw [List.append_nil] at wire
    change (Wire.decode .uint (.returned (Wire.pack 32 n))).reply = .returned v at output
    rw [wire] at output
    have same : n = v := DSL.Reply.returned.inj output
    subst v r
    exact ⟨trace,t,adm,post,settled.2.1⟩

end FormalEVM.Proof.ViewRouter.Peer
