import FormalEVM.CurveLP.Issue
import FormalEVM.IR.Auto.Batch.Realized

/-! The peer catalog is derived from the published signatures. There is
one bridge for all local implementations, independent of their branch paths. -/
namespace FormalEVM.CurveLP.External
open EVM IR.Auto.Batch DSL.Fixed World.Execution
open DSL.CurveLP
set_option maxRecDepth 16000
set_option maxHeartbeats 1400000

def profile : Leaf.Profile LP.Scope :=
  ⟨code, contract, fun live s st => Valid s ∧ Represents live st s, LP.Emitted, result false, LP.reserve⟩

def entries : List Header :=
  [Leaf.header (method .totalSupply), Leaf.header (method .mint), Leaf.header (method .burnFrom)]

def supports (hs : List Header) : Bool := hs.all (fun h => decide (h ∈ entries))

theorem receipt {j : State} {f : World.Frame} {live : LP.Scope} {s : DSL.State} {ans : Leaf.Result}
    (native : World.Calls.precompile f.codeAt = false) (installed : j.ledger.code f.codeAt = code)
    (real : Realizes live (context j f) (World.Pure.input f) false (project j f.owner) s ans) :
    Leaf.Receipt (profile.repr live) (profile.events (context j f) (project j f.owner))
      profile.output profile.cap j f s ans := by
  lift_realized real using native,installed

local macro "bind_issue " impl:ident spec:ident : tactic =>
  `(tactic| (
    intro j f native installed i zero size tag clean live s valid
    change Valid s ∧ Represents live (project j f.owner) s at valid
    let a := Token.arg (World.Pure.input f) 4
    let n := Token.arg (World.Pure.input f) 36
    change DSL.Fixed.accepts [.address,.uint] [a,n] = true at clean
    simp only [DSL.Fixed.accepts,Atom.accepts,Bool.and_eq_true,decide_eq_true_eq,and_true] at clean
    have proof := $impl (i := World.Pure.input f) (e := context j f)
      ⟨zero,size,tag⟩ valid.1 valid.2
    rw [ite_eq_left clean.1] at proof
    refine ⟨_, ?_, receipt native installed proof⟩
    exact ($spec valid.1 f.sender.isLt clean.1 clean.2).mpr rfl))

theorem implemented : ∀ h ∈ entries, profile.Method h := by
  intro h mem
  simp only [entries,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl
  · intro j f native installed i zero size tag _ live s valid
    change Valid s ∧ Represents live (project j f.owner) s at valid
    have checked := totalSupply (i := World.Pure.input f) (e := context j f)
      ⟨zero,size,tag,rfl⟩ valid.1 valid.2
    refine ⟨_, ?_, receipt native installed checked⟩
    exact (view_iff (v := .totalSupply) valid.1 f.sender.isLt (by simp [View.Valid,View.args])).mpr
      ⟨rfl,rfl⟩
  · bind_issue mint mint_iff
  · bind_issue burnFrom burnFrom_iff

theorem effects {methods : List Header} (ok : supports methods = true) :
    profile.Effects methods :=
  Leaf.Profile.effects fun h used => implemented h (of_decide_eq_true (List.all_eq_true.mp ok h used))

end FormalEVM.CurveLP.External
