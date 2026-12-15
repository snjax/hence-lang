import FormalEVM.IR.Auto.ServiceDecoder
import FormalEVM.IR.Auto.QuoteReplay

/-! Quotations with a shared price implementation and two saved return PCs.
    This verifies the route to the reserve query and the pricing fragment.
    The STATICCALL and its child are separate proof obligations. -/
namespace FormalEVM.IR.Auto.ServiceQuotes
open EVM DSL.Exchange QuoteReplay

def linked (raw : List Nat) (deps : DSL.Service.Imports) (rs : List ServiceReplay.Decoder)
    (routes : List Route) : Bool :=
  match DSL.Service.parse raw deps with
  | .error _ => false
  | .ok p =>
    decide (routes.length = 4) &&
    [(Direction.ethToToken, Exact.input), (.ethToToken, .output), (.tokenToEth, .input),
      (.tokenToEth, .output)].all (fun (d,e) => routes.any (fun r => r.direction == d && r.exact == e)) &&
    routes.all (fun r => p.base.contract.methods.contains r.method &&
      rs.any (fun d => d.name == r.name && d.types == [.uint] &&
        d.start == Bucket.body r.entry.pc 36 && d.finish == d.start && d.excludeSelf.isNone))

def balance (code : Bytes) (queryAt reply exit reject : Nat) : Bool :=
  Region.sees code queryAt [.op 0x5b] &&
  balancePath code (queryAt+1) reply reject &&
  Region.sees code exit [.op 0x5b,.op 0x90,.op 0x56] &&
  decide (reply ∈ jumpdests code)

structure Routed (code : Bytes) (plan : Bucket.Plan) (r : Route) (queryAt reply exit : Nat) : Prop where
  member : r.entry ∈ plan.methods
  selector : methodID r.method.toSignature.canonical = r.entry.tag
  gate : Bucket.gate code r.entry.pc 36 (GatedBucket.rejectPC plan) = true
  path : ∀ (i : Input) (e : Storage.Env) (s : Storage.State),
    Storage.Plain code i e ⟨Bucket.body r.entry.pc 36,[],[]⟩ s 43
      ⟨if read 32 (i.data.drop 4) = 0 then GatedBucket.rejectPC plan else queryAt,
        [read 32 (i.data.drop 4),r.resumeAt,reply],[]⟩ s
  resume : continuation code r exit (GatedBucket.rejectPC plan) = true

theorem Routed.pricePath {code plan r q reply exit} (h : Routed code plan r q reply exit)
    (i : Input) (m : Bytes) (x y n : Nat)
    (wx : x < modulus) (wy : y < modulus) (wn : n < modulus) (pos : 0 < n) :
    Path code i ⟨r.priceAt,[x,y,n,reply],m⟩
      (Exchange.Price.fee (GatedBucket.rejectPC plan) exit r.exact (price r.exact x y n))
      ((Exchange.Price.landing (GatedBucket.rejectPC plan) exit m
        (Exchange.Price.evaluate r.exact x y n) (price r.exact x y n)).withTail [reply]) :=
  Exchange.Price.runTail (Bool.and_eq_true_iff.mp h.resume).2 i m [reply]
    (by simp) x y n wx wy wn (.inl pos)

structure Certificate (raw : List Nat) (deps : DSL.Service.Imports) (code : Bytes)
    (plan : Bucket.Plan) (ts : ServiceReplay.Targets) (receiver : Nat)
    (hs : List ServiceReplay.Header) (rs : List ServiceReplay.Decoder)
    (routes : List Route) (queryAt reply exit : Nat) : Prop where
  decoded : ServiceReplay.Decoding raw deps code plan ts receiver hs rs
  parsed : linked raw deps rs routes = true
  query : balance code queryAt reply exit (GatedBucket.rejectPC plan) = true
  paths : ∀ r ∈ routes, Routed code plan r queryAt reply exit

end FormalEVM.IR.Auto.ServiceQuotes
