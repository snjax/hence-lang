import FormalEVM.DSL.Exchange.Source
import FormalEVM.Exchange.Price
import FormalEVM.IR.StaticABI
import FormalEVM.Proof.Blocks

/- The proposal chooses layout, entry positions and quote roles. Replay uses
   the original source bytes and runtime only. No names are special. -/
namespace FormalEVM.IR.Auto.QuoteReplay
open EVM DSL.Exchange

structure Route where
  name : String
  direction : Direction
  exact : Exact
  entry : Bucket.Method
  resumeAt : Nat
  priceAt : Nat

def Route.method (r : Route) := {quote r.direction r.exact with name := r.name}

def source (raw : List Nat) (code : Bytes) (plan : Bucket.Plan) (routes : List Route) : Bool :=
  match DSL.Source.parse raw DSL.Exchange.imports with
  | .error _ => false
  | .ok p =>
    let methods := p.contract.methods
    (methods.map (fun m => methodID m.toSignature.canonical) == plan.methods.map (·.tag)) &&
    (methods.zip plan.methods).all (fun (m,b) => Bucket.gate code b.pc (StaticABI.size m) 48 &&
      (routes.all fun r => r.name != m.name || (m == r.method && b == r.entry))) &&
    (routes.all fun r => methods.contains r.method) &&
    decide (routes.length = 4) &&
    [(Direction.ethToToken, Exact.input), (.ethToToken, .output), (.tokenToEth, .input),
      (.tokenToEth, .output)].all fun (d,e) => routes.any (fun r => r.direction == d && r.exact == e)

/-- Match restored stack order, jump destination and the two checked
    price kernels against the same image as the ABI router. -/
def continuation (code : Bytes) (r : Route) (reply : Nat) (reject : Nat := 48) : Bool :=
  let order := match r.direction with
    | .ethToToken => [Region.Insn.op 0x5f, .op 0x51, .op 0x47]
    | .tokenToEth => [Region.Insn.op 0x47, .op 0x5f, .op 0x51]
  decide (r.resumeAt ∈ jumpdests code) &&
  Region.sees code r.resumeAt ([.op 0x5b] ++ order ++ [.lit 2 r.priceAt, .op 0x56]) &&
  Exchange.Price.check code r.priceAt reject reply r.exact

/-- Pin the shared balanceOf(self) request, return-size guard and reply
    endpoint. The proof of the child execution is separate. -/
def balancePath (code : Bytes) (queryAt reply : Nat) (reject : Nat := 48) : Bool :=
  Region.sees code queryAt [
    .lit 4 (methodID DSL.Exchange.query.method.canonical), .lit 1 224, .op 0x1b, .op 0x5f, .op 0x52,
    .op 0x30, .lit 1 4, .op 0x52, .lit 1 32, .op 0x5f, .lit 1 36, .op 0x5f, .op 0x5f, .op 0x54,
    .op 0x5a, .op 0xfa, .op 0x15, .lit 1 32, .op 0x3d, .op 0x10, .op 0x17, .lit 1 reject, .op 0x57,
    .op 0x90, .op 0x56] &&
  Region.sees code reply [.op 0x5b, .op 0x5f, .op 0x52, .lit 1 32, .op 0x5f, .op 0xf3]

structure Routed (code : Bytes) (plan : Bucket.Plan) (r : Route) (query reply : Nat) : Prop where
  member : r.entry ∈ plan.methods
  selector : methodID r.method.toSignature.canonical = r.entry.tag
  gate : Bucket.gate code r.entry.pc 36 48 = true
  path : ∀ (i : Input) (e : Storage.Env) (s : Storage.State),
    Storage.Plain code i e ⟨Bucket.body r.entry.pc 36,[],[]⟩ s 40
      ⟨if read 32 (i.data.drop 4) = 0 then 48 else query,
        [read 32 (i.data.drop 4),r.resumeAt],[]⟩ s
  resume : continuation code r reply = true

structure Certificate (raw : List Nat) (code : Bytes) (plan : Bucket.Plan)
    (routes : List Route) (query reply : Nat) : Prop where
  parsed : source raw code plan routes = true
  checked : Bucket.check code plan = true
  closed : plan.fallback = none
  reject : Region.reject code 48 = true
  balance : balancePath code query reply = true
  paths : ∀ r ∈ routes, Routed code plan r query reply

variable {raw : List Nat} {code : Bytes} {plan : Bucket.Plan} {routes : List Route}
  {query reply : Nat} {r : Route}

theorem Certificate.unknown (c : Certificate raw code plan routes query reply)
    {i : Input} (unknown : ∀ m ∈ plan.methods, Region.sig i ≠ m.tag)
    (e : Storage.Env) (s : Storage.State) (gas : Nat) :
    Storage.run code i e gas s = Region.denied s (Bucket.cost plan i + 5) gas :=
  Bucket.denied c.checked (Bucket.absent_iff.mpr unknown) (.inr c.closed) e s gas

theorem Certificate.badCall (c : Certificate raw code plan routes query reply)
    (member : r ∈ routes) {i : Input} (hit : Region.sig i = r.entry.tag)
    (bad : ¬Region.allowed 36 i) (e : Storage.Env) (s : Storage.State) (gas : Nat) :
    Storage.run code i e gas s = Region.denied s (Bucket.cost plan i + 29 + 5) gas := by
  have h := c.paths r member
  have pre := Bucket.gated c.checked h.member h.gate c.reject hit e s
  rw [ite_eq_right bad] at pre
  exact Region.abort c.reject (by simp) pre gas

/-- All well-decoded quotes reach the shared balance query or the zero
    rejection, with precisely the original storage and a bounded stack. -/
theorem Certificate.enter (c : Certificate raw code plan routes query reply)
    (member : r ∈ routes) {i : Input} (ok : StaticABI.Decodes r.method i)
    (e : Storage.Env) (s : Storage.State) :
    Storage.Plain code i e {} s (Bucket.cost plan i + 29 + 40)
      ⟨if read 32 (i.data.drop 4) = 0 then 48 else query,
        [read 32 (i.data.drop 4),r.resumeAt],[]⟩ s := by
  have h := c.paths r member
  have pre := Bucket.gated c.checked h.member h.gate c.reject (ok.1.trans h.selector) e s
  have len : StaticABI.size r.method = 36 := by
    cases r with
    | mk _ d t _ _ _ => cases d <;> cases t <;> rfl
  have allowed := ok.2.1
  rw [len] at allowed
  rw [ite_eq_left allowed] at pre
  exact Storage.join pre (h.path i e s)

theorem Certificate.zero (c : Certificate raw code plan routes query reply)
    (member : r ∈ routes) {i : Input} (ok : StaticABI.Decodes r.method i)
    (zero : read 32 (i.data.drop 4) = 0) (e : Storage.Env) (s : Storage.State) (gas : Nat) :
    Storage.run code i e gas s = Region.denied s (Bucket.cost plan i + 29 + 40 + 5) gas := by
  have path := c.enter member ok e s
  rw [ite_eq_left zero] at path
  exact Region.abort c.reject (by simp) path gas

end FormalEVM.IR.Auto.QuoteReplay
