import FormalEVM.IR.Auto.Batch.ExtendCatalog
import FormalEVM.IR.Auto.Batch.PairScope
import FormalEVM.LP.History

/-! For a writable ledger, require separation only on a finite set of actual
owner/spender pairs. A sample can select the keys. Future requests may change
the amount, recipient, ordering, gas and caller as long as their keys fit.
Coverage is checked at each direct and nested frame, including reverted calls. -/
namespace FormalEVM.IR.Auto.Batch.Leaf.Ledger
open EVM World.Execution

def pair (f : World.Frame) := LP.pairOf ⟨World.Pure.input f,{caller := f.sender.val},f.gas,none,true⟩

def simple (m : Token.Method) := header (LP.method m).toSignature (by cases m <;> decide +kernel)

def key (f : World.Frame) : Option PairScope.Key :=
  let i := World.Pure.input f
  (LP.dispatch i).bind fun m =>
    if matchesHeader (simple m) f then pair f m else none

def collect (token : World.Address) (fs : List World.Frame) :=
  ((fs.filter (·.owner == token)).filterMap key).eraseDups

def separated (keys : List PairScope.Key) :=
  PairScope.check (fun k => LP.limit k.1 k.2) keys

structure Domain where
  keys : List PairScope.Key
  checked : separated keys = true

def Domain.live (d : Domain) := PairScope.scope d.keys

theorem Domain.separate (d : Domain) : LP.Separate d.live :=
  PairScope.separate d.checked

def resolve (h : DSL.Fixed.Header) := Token.all.find? (fun m => (LP.method m).name == h.name)

private theorem resolved (m : Token.Method) : resolve (simple m) = some m := by
  cases m <;> rfl

def Domain.permit (d : Domain) : Filter := fun h f =>
  ((resolve h).bind (pair f)).all (d.keys.contains ·)

theorem Domain.uses (d : Domain) {m : Token.Method} {f : World.Frame}
    (j : State) (permitted : d.permit (simple m) f = true) :
    LP.Uses d.live (context j f) (World.Pure.input f) m := by
  simp only [permit,resolved,Option.bind_some] at permitted
  cases m <;> simp [LP.Uses,live,PairScope.scope,pair,LP.pairOf,context] at permitted ⊢ <;> assumption

end FormalEVM.IR.Auto.Batch.Leaf.Ledger
