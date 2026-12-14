import FormalEVM.Token.Certified
import FormalEVM.Token.Deployment

/- The statement a FixedToken user checks against the source contract and
   the literal creation/runtime byte strings. No generated definitions enter
   the statement, including the ABI decoder, frame machine or storage map. -/
namespace FormalEVM.Token.Fixed
open EVM EVM.Deployment

inductive Reachable (spec : DSL.Contract) : DSL.State → Prop
  | deploy {creator logs s} :
      spec.initializes creator [] {result := .success 0,trace := logs} s → Reachable spec s
  | call {s name args sender isStatic out next} :
      Reachable spec s →
      spec.admits name {args,sender,read := s,static := isStatic} [] out next → Reachable spec next

def Admits (spec : DSL.Contract) (m : Method) (i : Input) (e : Storage.Env) (s : DSL.State) :=
  spec.admits (method m).name
    {args := arguments m i,sender := e.caller,read := s,static := e.static} []

def Runtime (spec : DSL.Contract) (image : Bytes) : Prop :=
  ∀ (keys : Scope) (i : Input) (e : Storage.Env) (st : Storage.State) (s : DSL.State),
    Reachable spec s → e.caller < 2^160 → Represents keys st s →
    (∀ m, Decodes m i → Covers keys i e m) →
    ((∀ m, ¬ Decodes m i) ∧
      ∃ cost, ∀ gas, Storage.run image i e gas st = ((Bill.mk cost true []).settle gas, st)) ∨
    (∃ m, Decodes m i ∧ (∀ other, Decodes other i → m = other) ∧
      ∃ out next, (∀ a b, Admits spec m i e s a b ↔ a = out ∧ b = next) ∧
        ReceiptFor image keys (method m).output i e st s out next)

/-- The state and initialization witness apply to the successful installation
    branch. The same equation handles invalid transactions, revert and out of gas. -/
def Creates (spec : DSL.Contract) (init runtime : Bytes) : Prop :=
  ∀ (sender addr value gas : Nat) (access : AccessList),
    let entry := initial addr access
    let intrinsic := EVM.Deployment.base init + accessFee access
    let price := intrinsic + Creation.cost sender entry + deposit runtime
    ∃ post, EVM.Deployment.run init sender addr value gas access =
        (if value ≠ 0 then reject gas intrinsic (intrinsic + 20) []
         else if sender = 0 then reject gas intrinsic (intrinsic + 54) Creation.invalidReceiver
         else install gas intrinsic price runtime post) ∧
      (sender ≠ 0 → sender < 2^160 →
        ∃ s logs, spec.initializes sender [] {result := .success 0,trace := logs} s ∧
          Trace (Creation.env sender addr) entry logs post.logs ∧
          ∀ keys, Apart keys (.balance sender) → Represents keys post s)

structure Conforms (spec : DSL.Contract) (init runtime : Bytes) : Prop where
  deploy : Creates spec init runtime
  methods : Runtime spec runtime

end FormalEVM.Token.Fixed
