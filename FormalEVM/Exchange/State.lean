import FormalEVM.Exchange.Decode
import FormalEVM.DSL.Exchange.Setup
import FormalEVM.DSL.Exchange.Ledger
import FormalEVM.LP.Request

namespace FormalEVM.Exchange
open EVM IR
open Token (arg)
set_option maxRecDepth 24000
set_option maxHeartbeats 800000

def factorySlot : Nat := 3*2^159

structure Represents (live : LP.Scope) (st : Storage.State) (s : DSL.State) : Prop where
  lp : LP.Represents live st s
  token : st.current 0 = DSL.Exchange.token s
  factory : st.current factorySlot = DSL.Exchange.factory s

variable {live : LP.Scope} {st u : Storage.State} {s : DSL.State}

theorem Represents.empty (live : LP.Scope) : Represents live {} DSL.empty :=
  ⟨LP.Represents.empty live,rfl,rfl⟩

theorem Represents.same (r : Represents live st s) (eq : u.current = st.current) :
    Represents live u s :=
  ⟨r.lp.same eq,by rw [eq,r.token],by rw [eq,r.factory]⟩

def configured (st : Storage.State) (e : Storage.Env) (asset : Nat) :=
  (((st.touch 0).touch factorySlot).store e 0 asset).store e factorySlot e.caller

theorem Represents.install (r : Represents live st s) (e : Storage.Env) (asset : Nat) :
    Represents live (configured st e asset) (DSL.Exchange.installed s e.caller asset) := by
  have saved (x : Nat) (token : x ≠ 0) (factory : x ≠ factorySlot) :
      (configured st e asset).current x = st.current x := by
    unfold configured
    rw [Storage.State.store_other _ _ factory,Storage.State.store_other _ _ token]
    rfl
  constructor
  · constructor
    · exact (saved 1 (by decide) (by decide)).trans r.lp.total
    · intro a ha
      exact (saved (LP.units a) (by unfold LP.units; omega)
        (by unfold LP.units factorySlot; omega)).trans (r.lp.funds a ha)
    · intro a b scope
      have large := LP.limit_ge a b
      exact (saved (LP.limit a b) (by omega)
        (by unfold factorySlot; omega)).trans (r.lp.limits a b scope)
  · unfold configured
    rw [Storage.State.store_other _ _ (show 0 ≠ factorySlot by decide),Storage.State.store_at]
    rfl
  · exact Storage.State.store_at ..

/-- The external quote methods use the world semantics. All the other
    methods are independent of other accounts. -/
def localCall (m : Method) := index m < 12

def inherited : Method → Option Token.Method
  | .totalSupply => some .totalSupply
  | .balanceOf => some .balanceOf
  | .allowance => some .allowance
  | .transfer => some .transfer
  | .approve => some .approve
  | .transferFrom => some .transferFrom
  | _ => none

def Uses (live : LP.Scope) (e : Storage.Env) (i : Input) (m : Method) : Prop :=
  match inherited m with
  | some k => LP.Uses live e i k
  | none => True

def commit (st : Storage.State) (e : Storage.Env) (i : Input) (m : Method) : Storage.State :=
  match inherited m with
  | some k => LP.commit st e i k
  | none => match m with
    | .setup => configured st e (arg i 4)
    | .factoryAddress => st.touch factorySlot
    | _ => st.touch 0

def output (m : Method) (x : Nat) :=
  if (method m).output = .unit then [] else write 32 x

inductive RealizesFrom (origin : Frame) (c : Bytes) (live : LP.Scope) (e : Storage.Env) (i : Input) (m : Method)
    (st : Storage.State) (s : DSL.State) : DSL.Outcome × DSL.State → Prop
  | success {t : DSL.State} {x : Nat} {trace : List DSL.Effect}
      (fits : x < modulus) (valid : DSL.Exchange.Valid t)
      (clean : DSL.Ambient.Clean s → DSL.Ambient.Clean t)
      (rep : Represents live (commit st e i m) t)
      (logs : LP.Emitted e st trace (commit st e i m).logs)
      (done : FinishedFrom origin c i e st LP.reserve false (output m x) (commit st e i m)) :
      RealizesFrom origin c live e i m st s (⟨.success x,trace⟩,t)
  | failure (done : FinishedFrom origin c i e st LP.reserve true [] st) :
      RealizesFrom origin c live e i m st s (DSL.LP.failed .empty s)
  | staticViolation (ro : e.static = true) (done : ∀ gas, Storage.drive c i e st (gas+1) gas origin st = (.exception,st)) :
      RealizesFrom origin c live e i m st s (DSL.LP.failed .staticViolation s)

abbrev Realizes := RealizesFrom {} code

def admits (s : DSL.State) (e : Storage.Env) (i : Input) (m : Method)
    (out : DSL.Outcome) (t : DSL.State) :=
  DSL.Exchange.program.contract.admits (method m).name
    {sender := e.caller,args := StaticABI.args (method m) i,read := s,static := e.static} [] out t

def VerifiedFrom (origin : Frame) (c : Bytes) (live : LP.Scope) (e : Storage.Env) (i : Input) (m : Method)
    (st : Storage.State) (s : DSL.State) : Prop :=
  ∃ out t, (∀ o u, admits s e i m o u ↔ (o,u) = (out,t)) ∧ RealizesFrom origin c live e i m st s (out,t)

abbrev Verified := VerifiedFrom {} code

end FormalEVM.Exchange
