import FormalEVM.Token.Transfer
import FormalEVM.Token.TransferFrom
import FormalEVM.Token.QueryReceipt
import FormalEVM.Token.Approve

namespace FormalEVM.Token
open EVM
open DSL.Examples.Token (Reachable)
set_option maxRecDepth 16000
set_option maxHeartbeats 240000
attribute [local irreducible] arg

/-- Only the keys needed by the actual method must belong to the scope.
    Writes are required to be disjoint from other observed logical cells. -/
def Covers (keys : Scope) (i : Input) (e : Storage.Env) : Method → Prop
  | .name | .symbol | .decimals | .totalSupply => True
  | .balanceOf => keys (.balance (arg i 4))
  | .allowance => keys (.allowance (arg i 4) (arg i 36))
  | .approve => Apart keys (.allowance e.caller (arg i 4))
  | .transfer => Move.Layout keys e.caller (arg i 4)
  | .transferFrom => Move.Layout keys (arg i 4) (arg i 36) ∧
      keys (.allowance (arg i 4) e.caller) ∧ Apart keys (.allowance (arg i 4) e.caller)

def Admits (m : Method) (i : Input) (e : Storage.Env) (s : DSL.State) :=
  DSL.Examples.Token.admits (method m).name
    {args := arguments m i,sender := e.caller,read := s,static := e.static} []

def MatchesMethod (image : Bytes) (keys : Scope) (m : Method) (i : Input)
    (e : Storage.Env) (st : Storage.State) (s : DSL.State) : Prop :=
  ∃ out next, (∀ a b, Admits m i e s a b ↔ a = out ∧ b = next) ∧
    ReceiptFor image keys (method m).output i e st s out next

/-- Independent of the code generator and the method dispatch strategy. -/
def Implements (image : Bytes) : Prop :=
  ∀ (keys : Scope) (i : Input) (e : Storage.Env) (st : Storage.State) (s : DSL.State),
    Reachable s → e.caller < 2^160 → Represents keys st s →
    (∀ m, Decodes m i → Covers keys i e m) →
    ((∀ m, ¬ Decodes m i) ∧
      ∃ cost, ∀ gas, Storage.run image i e gas st = ((Bill.mk cost true []).settle gas, st)) ∨
    (∃ m, Decodes m i ∧ (∀ other, Decodes other i → m = other) ∧
      MatchesMethod image keys m i e st s)

variable {keys : Scope} {i : Input} {e : Storage.Env} {st : Storage.State} {s : DSL.State}

private theorem constantMethod (a : Metadata) (ok : Decodes a.methodTag i)
    (valid : Reachable s) (caller : e.caller < 2^160) (rep : Represents keys st s) :
    MatchesMethod code keys a.methodTag i e st s := by
  have args : arguments a.methodTag i = [] := by cases a <;> rfl
  refine ⟨_,_,?_,a.receipt ok valid caller rep⟩
  unfold Admits
  rw [args]
  exact (a.certified ok.1 e st s valid caller).1

private theorem pair {m : Method} (ok : Decodes m i) (h : m = .transfer ∨ m = .approve) :
    arg i 4 < 2^160 := by
  have z := (clean m i).mpr ok.2
  have eq : dirty m i = arg i 4 >>> 160 := by rcases h with rfl|rfl <;> rfl
  rwa [eq,Nat.shiftRight_eq_div_pow,Nat.div_eq_zero_iff_lt (by decide)] at z

theorem methodCorrect (m : Method) (ok : Decodes m i) (valid : Reachable s)
    (caller : e.caller < 2^160) (rep : Represents keys st s) (covers : Covers keys i e m) :
    MatchesMethod code keys m i e st s := by
  cases m with
  | name => exact constantMethod .name ok valid caller rep
  | symbol => exact constantMethod .symbol ok valid caller rep
  | decimals => exact constantMethod .decimals ok valid caller rep
  | totalSupply => exact constantMethod .totalSupply ok valid caller rep
  | balanceOf =>
    have eq := rep _ (show keys (.balance (arg i 4)) from covers)
    simp only [Cell.Matches,Cell.key,Cell.slot] at eq
    exact ⟨_,_,(balanceOfCertified ok e st s valid caller eq).1,
      balanceOfReceipt ok valid caller rep covers⟩
  | allowance =>
    have eq := rep _ (show keys (.allowance (arg i 4) (arg i 36)) from covers)
    simp only [Cell.Matches,Cell.key,Cell.slot] at eq
    exact ⟨_,_,(allowanceCertified ok e st s valid caller eq).1,
      allowanceReceipt ok valid caller rep covers⟩
  | transfer =>
    have fit : arg i 36 < 2^256 := by unfold arg; exact read_lt 32 _
    refine ⟨_,_,?_,transferReceipt (e := e) ok valid.valid.1 rep covers⟩
    intro out next
    exact DSL.Examples.Token.transfer_iff valid.valid.1 caller (pair ok (.inl rfl)) fit
  | approve =>
    have fit : arg i 36 < 2^256 := by unfold arg; exact read_lt 32 _
    refine ⟨_,_,?_,approveReceipt (e := e) ok rep covers⟩
    intro out next
    exact DSL.Examples.Token.approve_iff valid.valid.1 caller (pair ok (.inr rfl)) fit
  | transferFrom =>
    have both : arg i 4 < 2^160 ∧ arg i 36 < 2^160 := by
      have addr := ok.2
      rw [DSL.Signature.accepts,typed] at addr
      simp [arguments,inputTypes,DSL.Ty.fits] at addr
      exact ⟨addr.1,addr.2.1⟩
    have fit : arg i 68 < 2^256 := by unfold arg; exact read_lt 32 _
    unfold Covers at covers
    refine ⟨_,_,?_,transferFromReceipt (e := e) ok valid rep covers.1 covers.2.1 covers.2.2⟩
    intro out next
    exact DSL.Examples.Token.transferFrom_iff valid.valid.1 caller both.1 both.2 fit

/-- All byte strings, call values, static flags and frame budgets, including
    malformed requests, from each reachable state with the specified layout. -/
theorem certified : Implements code := by
  intro keys i e st s valid caller rep covers
  by_cases h : ∃ m, Decodes m i
  · obtain ⟨m,ok⟩ := h
    exact .inr ⟨m,ok,fun _ other => unambiguous ok other,
      methodCorrect m ok valid caller rep (covers m ok)⟩
  · have no := not_exists.mp h
    obtain ⟨cost,path⟩ := malformed i no
    exact .inl ⟨no,cost,path e st⟩

end FormalEVM.Token
