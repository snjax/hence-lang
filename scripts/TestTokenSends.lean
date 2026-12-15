import FormalEVM.IR.Auto.Batch.TokenSends

namespace FormalEVM.IR.Auto.Batch.Timed.TestTokenSends
open EVM World.Execution DSL.Fixed Coverage FrameProof

def sendTo : Header := ⟨"transfer", [.scalar .address, .scalar .uint], [.scalar .bool], false⟩
def pull : Header := ⟨"transferFrom", [.scalar .address, .scalar .address, .scalar .uint],
  [.scalar .bool], false⟩

/- Same invocation as a generated certificate. The inferred catalog must
match every argument and the output type. -/
example {σ : Type} {init rt : Bytes} {plan : Plan} {ctor : Constructor σ}
    {encode : σ → List Nat} {inv P : σ → Prop} {router : Bucket.Plan}
    {events : List Event} {ds : List (Endpoint σ)} {groups : List (Group σ)}
    {ready : σ → Storage.State → Prop} {name : String} {spec : Sends.Spec σ}
    (certified : Certified init rt plan ctor encode inv router events ds groups ready)
    (methods : Sends.Claim P ds name spec) (pre : ∀ a s, ready a s → P a)
    (covered : Calls.covered ds groups name = true) (inj : ∀ x y, encode x = encode y → x = y) :
    TokenOutgoing rt router ds groups encode ready name spec [pull,sendTo] :=
  (certified.outgoing methods pre covered inj).tokens (TokenPeer.effects (by decide +kernel))

#guard_msgs (drop info) in
#check_failure (TokenPeer.effects (hs := [pull,{sendTo with outputs := []}]) (by decide +kernel))

variable {j : State} {f : World.Frame} {a : Outcome} {scope : Token.Scope} {s t : DSL.State}
    {m : Token.Method} {x src dst n : Nat}

example (payment : Calls.Payment scope ⟨x,pull,[src,dst,n]⟩ j f a s t m) :
    Calls.Delta scope j f a src dst n :=
  payment.transferFrom rfl rfl

example (payment : Calls.Payment scope ⟨x,sendTo,[dst,n]⟩ j f a s t m) :
    Calls.Delta scope j f a f.sender.val dst n :=
  payment.transfer rfl rfl

/- Even the physical word is unchanged for a transfer to the sender. -/
example (payment : Calls.Payment scope ⟨x,sendTo,[f.sender.val,n]⟩ j f a s t m) :
    (project a.pending f.owner).current (Token.balanceSlot f.sender.val) =
      (project j f.owner).current (Token.balanceSlot f.sender.val) := by
  have delta := payment.transfer rfl rfl
  exact Nat.add_right_cancel (delta.2.2.2 _ delta.1)

#guard_msgs (drop info) in
#check_failure (fun (payment : Calls.Payment scope ⟨x,pull,[src,dst,n]⟩ j f a s t m) =>
  (show Calls.Delta scope j f a dst src n from payment.transferFrom rfl rfl))

#guard_msgs (drop info) in
#check_failure (fun (payment : Calls.Payment scope ⟨x,sendTo,[dst,n]⟩ j f a s t m) =>
  (show Calls.Delta scope j f a f.sender.val dst (n+1) from payment.transfer rfl rfl))

end FormalEVM.IR.Auto.Batch.Timed.TestTokenSends
