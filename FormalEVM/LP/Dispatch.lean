import FormalEVM.LP.Segments
import FormalEVM.DSL.LP
import FormalEVM.IR.IndexedGuard
import FormalEVM.Token.Address

namespace FormalEVM.LP
open EVM IR
open Token (Method arg)
set_option maxHeartbeats 2200000
set_option maxRecDepth 12000

def method (m : Method) :=
  DSL.LP.contract.methods[(Token.header m).index]'(by cases m <;> decide +kernel)

theorem complete : Token.all.map method = DSL.LP.contract.methods := by decide +kernel

def Decodes (m : Method) (i : Input) : Prop :=
  i.value = 0 ∧ 4 + 32 * (method m).inputs.length ≤ i.data.length ∧
  Region.sig i = methodID (method m).toSignature.canonical ∧
  (method m).toSignature.accepts (Token.arguments m i) = true

theorem decoded_iff (m : Method) (i : Input) :
    Decodes m i ↔ Token.Accepts m i ∧ Token.dirty m i = 0 := by
  rw [Token.cleanInputs m i (method m).toSignature (by cases m <;> rfl)]
  unfold Decodes Token.Accepts
  rw [and_assoc,and_assoc]
  cases m <;> rfl

theorem unique {m n : Method} {i : Input} (p : Decodes m i) (q : Decodes n i) : m = n :=
  Token.unique ((decoded_iff _ _).mp p).1 ((decoded_iff _ _).mp q).1

/-- Read the destination from the packed table. The checks below validate all
    buckets, including unused slots, and the full selector at each target. -/
def start (m : Method) := Indexed.entry code (Indexed.slot (Token.header m).selector)

def body (m : Method) := Indexed.body (start m) (Token.header m).size
def price (m : Method) := 40 + Indexed.price (Token.header m).size

def dispatch (i : Input) := Token.bucket (Token.slot (Token.sig i))

theorem rejectValid : Region.reject code reject = true := by
  unfold Region.reject
  rw [destinations]
  decide +kernel

private theorem checked : Indexed.check code = true := by decide +kernel

private theorem safe : ∀ idx : Fin 32, Indexed.entry code idx ∈ jumpdests code := by
  rw [destinations]
  decide +kernel

private theorem positions : ∀ idx : Fin 32, Indexed.entry code idx =
    ((Token.bucket idx).map start).getD reject := by decide +kernel

private theorem guards (m : Method) :
    Indexed.guard code (start m) (Token.header m).selector (Token.header m).size reject = true := by
  unfold Indexed.guard
  rw [destinations]
  cases m <;> decide +kernel

theorem lookup (i : Input) :
    Path code i {} 40 ⟨((dispatch i).map start).getD reject,[Token.sig i],[]⟩ := by
  have p := Indexed.route (i := i) checked safe
  have pc : Indexed.entry code (Indexed.slot (Region.sig i)) =
      ((dispatch i).map start).getD reject := positions ⟨_,Indexed.bound i⟩
  rw [pc] at p
  exact p

theorem route (i : Input) (m : Method) (sel : dispatch i = some m) :
    Path code i {} (price m) ⟨if Token.Accepts m i then body m else reject,[],[]⟩ := by
  have p := lookup i
  rw [sel] at p
  have guard := Indexed.checkGuard (i := i) (guards m)
  change Path code i ⟨start m,[Token.sig i],[]⟩ _
    ⟨if Token.failed m i = 0 then body m else reject,[],[]⟩ at guard
  simp only [Token.checked] at guard
  exact p.trans guard

theorem enter {i : Input} {m : Method} (h : Token.Accepts m i) (e : Storage.Env) (s : Storage.State) :
    Storage.Plain code i e {} s (price m) ⟨body m,[],[]⟩ s := by
  have p := route i m (Token.selected h)
  rw [ite_eq_left h] at p
  exact Storage.Path.ofPure p

theorem unknown (i : Input) (bad : ∀ m, ¬ Token.Accepts m i) (e : Storage.Env) (s : Storage.State)
    (gas : Nat) : Storage.run code i e gas s =
      Region.denied s (((dispatch i).map price).getD 40+5) gas := by
  cases h : dispatch i with
  | none =>
    have p := lookup i
    rw [h] at p
    exact Region.abort rejectValid (by simp) (Storage.Path.ofPure p) gas
  | some m =>
    have p := route i m h
    rw [ite_eq_right (bad m)] at p
    exact Region.abort rejectValid (by simp) (Storage.Path.ofPure p) gas

end FormalEVM.LP
