import FormalEVM.IR.Auto.ServicePriceInputs
import FormalEVM.Market.Liquidity.Replay
import FormalEVM.World.GatedStorage
import FormalEVM.World.Send

/-! Check the local continuation of a successful direct price calculation.
    PCs come from the preceding price certificate and the proposed payout
    sites. The expected limits, stack, costs and recipient do not come from
    the lifter. An overpayment stops at the CALL, before any external effect. -/
namespace FormalEVM.IR.Auto.ServicePriceLimits
open EVM World.Execution
open DSL.Exchange (Direction Exact)

structure Targets where
  payToken : Nat
  payEth : Nat
  refund : Nat

/-- The ETH input case also covers receive, with limit 1 and the caller
    as recipient. The other three paths retain only the recipient. -/
def saved (dir : Direction) (k : Exact) (limit recipient : Nat) :=
  if ServicePriceInputs.fromValue dir k then [limit, recipient] else [recipient]

def landing (out : Targets) (reject : Nat) (i : Input) (caller x l t : Nat) (m : Bytes) :
    Direction → Exact → Nat × EVM.Frame
  | .ethToToken, .input =>
    if x < l then (23, ⟨reject,[x,t],m⟩)
    else (42, ⟨out.payToken,[x,i.value,x,t],m⟩)
  | .ethToToken, .output =>
    if i.value < x then (22, ⟨reject,[x,t],m⟩)
    else if i.value = x then (53, ⟨out.payToken,[read 32 (i.data.drop 4),x,x,t],m⟩)
    else (63, ⟨out.refund,[0,caller,i.value-x,0,0,0,0,x,t],m⟩)
  | .tokenToEth, .input =>
    if read 32 (i.data.drop 36) > x then (26, ⟨reject,[x,t],m⟩)
    else (46, ⟨out.payEth,[read 32 (i.data.drop 4),x,x,t],m⟩)
  | .tokenToEth, .output =>
    if read 32 (i.data.drop 36) < x then (26, ⟨reject,[x,t],m⟩)
    else (38, ⟨out.payEth,[x,read 32 (i.data.drop 4),x,t],m⟩)

/-- The same calldata, caller and storage state span every constituent
    fragment, including the branch which skips a zero refund. -/
structure Certificate (code : Bytes) (queryAt reject exit : Nat)
    (locks : ServiceReserve.Sites) (sites : ServicePriceInputs.Sites) (out : Targets) : Prop where
  inputs : ServicePriceInputs.Certificate code queryAt reject exit locks sites
  payouts : out.payToken ∈ jumpdests code ∧ out.payEth ∈ jumpdests code
  call : (code[out.refund]?.getD 0).toNat = 0xf1
  path : ∀ dir k (i : Input) (e : Storage.Env) (s : Storage.State) (x l t : Nat) (m : Bytes),
    i.value < modulus →
    let result := landing out reject i e.caller x l t m dir k
    Storage.Plain code i e ⟨(sites dir k).resume, x::saved dir k l t, m⟩ s result.1 result.2 s

variable {code : Bytes} {queryAt reject exit : Nat} {locks sites out}
  {dir : Direction} {k : Exact} {d : Snapshot} {x l t : Nat} {m : Bytes}

/-- Connect the post-price fragment to the same World cut points as
    ServicePriceInputs.Checked.quoted, including insufficient gas. -/
theorem Certificate.read (h : Certificate code queryAt reject exit locks sites out)
    (fit : d.input.value < modulus) :
    let result := landing out reject d.input d.caller x l t m dir k
    ReadPath code d ⟨(sites dir k).resume,x::saved dir k l t,m⟩ result.1 result.2 := by
  intro result p img snap cpu
  subst code d
  have path := h.path dir k (World.Pure.input p.env) (context p.journal p.env)
    (project p.journal p.env.owner) x l t m fit
  rw [← cpu] at path
  simpa only [result,snapshot,context,applyStorage,next,patch_project] using Gate.Linear.storage (p:=p) path

/-- On the refund path the callee is the sender, independent of the
    designated recipient. The stack below the send survives for payout. -/
theorem Certificate.refundSite (h : Certificate code queryAt reject exit locks sites out)
    {p : Process} (img : image p = code) (excess : x < p.env.value)
    (cpu : p.cpu = (landing out reject (World.Pure.input p.env) p.env.sender.val x l t m
      .ethToToken .output).2) (aligned : m.length % 32 = 0) :
    Send.Site p p.env.sender (p.env.value-x) [x,t] := by
  have hi : x < (World.Pure.input p.env).value := excess
  simp only [landing,ite_eq_right (Nat.not_lt_of_ge (Nat.le_of_lt hi)),
    ite_eq_right (Nat.ne_of_gt hi)] at cpu
  refine ⟨?_,by rw [cpu]; rfl,by rw [cpu]; exact aligned,by simp⟩
  rw [opcode,img,cpu]
  exact h.call

end FormalEVM.IR.Auto.ServicePriceLimits
