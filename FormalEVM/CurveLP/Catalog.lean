import FormalEVM.CurveLP.External
import FormalEVM.IR.Auto.Batch.ExtendCatalog

/-! The public history can include more LP selectors than the pool uses.
    Fixing all pairs makes approval reads total. No injectivity premise
    is needed because none of the six methods can write the table. -/
namespace FormalEVM.CurveLP.External
open IR.Auto.Batch DSL.Fixed World.Execution DSL.CurveLP
set_option maxRecDepth 16000
set_option maxHeartbeats 250000

def allPairs : LP.Scope := fun _ _ => True
def core : Leaf.Catalog LP.Scope :=
  ⟨profile,entries,fun _ _ _ _ h same => ⟨h.1,h.2.same same⟩,implemented⟩

def extra : List Header := [Leaf.header (method .balanceOf),Leaf.header (method .allowance),
  Leaf.header (method .transfer)]

/-- Match the certificate inputs to the concrete ordered list of ABI
    words. No proof of signature equality is supplied externally. -/
local macro "bind_ledger " tag:ident types:term:max words:term:max clean:ident
    zero:ident size:ident sig:ident : tactic =>
  `(tactic| (
    change DSL.Fixed.accepts $types $words = true at $clean:ident
    refine ⟨$zero,$size,$sig,?_⟩
    change DSL.Signature.accepts (LP.method $tag).toSignature $words = true
    unfold DSL.Signature.accepts
    rw [show (LP.method $tag).toSignature.inputs = $types from rfl]
    simpa [DSL.Fixed.accepts,Atom.accepts,DSL.Ty.fits] using $clean))

private theorem balanceOfMethod : (core.atScope allPairs).profile.Method (Leaf.header (method .balanceOf)) := by
  intro j f native image i zero size tag clean _ s valid
  change Valid s ∧ Represents allPairs (project j f.owner) s at valid
  have ok : LP.Decodes .balanceOf i := by
    bind_ledger Token.Method.balanceOf [.address] [Token.arg i 4] clean zero size tag
  refine ⟨_,?_,receipt native image (balanceOf (e := context j f) ok valid.1 valid.2)⟩
  exact (view_iff (v := .balanceOf (Token.arg i 4)) valid.1 f.sender.isLt
    (by simp [View.Valid,View.args,ok.first (by simp)])).mpr ⟨rfl,rfl⟩

private theorem allowanceMethod : (core.atScope allPairs).profile.Method (Leaf.header (method .allowance)) := by
  intro j f native image i zero size tag clean _ s valid
  change Valid s ∧ Represents allPairs (project j f.owner) s at valid
  have ok : LP.Decodes .allowance i := by
    bind_ledger Token.Method.allowance [.address,.address] [Token.arg i 4,Token.arg i 36] clean zero size tag
  refine ⟨_,?_,receipt native image (allowance (e := context j f) ok valid.1 valid.2 trivial)⟩
  exact (view_iff (v := .allowance (Token.arg i 4) (Token.arg i 36)) valid.1 f.sender.isLt
    (by simp [View.Valid,View.args,ok.first (by simp),ok.second (by simp)])).mpr ⟨rfl,rfl⟩

private theorem transferMethod : (core.atScope allPairs).profile.Method (Leaf.header (method .transfer)) := by
  intro j f native image i zero size tag clean _ s valid
  change Valid s ∧ Represents allPairs (project j f.owner) s at valid
  have ok : LP.Decodes .transfer i := by
    bind_ledger Token.Method.transfer [.address,.uint] [Token.arg i 4,Token.arg i 36] clean zero size tag
  change DSL.Fixed.accepts [.address,.uint] [Token.arg i 4,Token.arg i 36] = true at clean
  simp only [DSL.Fixed.accepts,Atom.accepts,Bool.and_eq_true,decide_eq_true_eq,and_true] at clean
  have impl := transfer (e := context j f) ok valid.1 valid.2 f.sender.isLt
  change Realizes allPairs (context j f) i false (project j f.owner) s
    (DSL.LP.sendResult s f.sender.val (Token.arg i 4) (Token.arg i 36) f.readOnly) at impl
  generalize eq : DSL.LP.sendResult s f.sender.val (Token.arg i 4) (Token.arg i 36) f.readOnly = z at impl
  obtain ⟨out,t⟩ := z
  refine ⟨(out,t),?_,receipt native image impl⟩
  exact (transfer_iff valid.1 f.sender.isLt clean.1 clean.2).mpr eq.symm

def catalog : Leaf.Catalog Unit := (core.atScope allPairs).extend extra (by
  intro h mem
  simp only [extra,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl
  · exact balanceOfMethod
  · exact allowanceMethod
  · exact transferMethod)

end FormalEVM.CurveLP.External
