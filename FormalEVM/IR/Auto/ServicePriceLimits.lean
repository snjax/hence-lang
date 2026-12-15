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

/-- A generated predicate on the selector and the empty-calldata bit.
    Its truth table on the real ABI is checked separately against the source.
    The symbolic execution below checks the added cost on every path. -/
structure Rule where
  select : Nat → Bool → Bool
  extra : Nat

structure Targets where
  payToken : Nat
  payEth : Nat
  refund : Nat
  rules : Direction → Exact → Rule

def Targets.strict (out : Targets) (i : Input) (dir : Direction) (e : Exact) : Bool :=
  (out.rules dir e).select (Region.sig i) (i.data.length == 0)

/-- The ETH input case also covers receive, with limit 1 and the caller
    as recipient. The other three paths retain only the recipient. -/
def saved (dir : Direction) (k : Exact) (limit recipient : Nat) :=
  if ServicePriceInputs.fromValue dir k then [limit, recipient] else [recipient]

/-- Branch over economic quantities, before assigning a PC or stack.
    The result of an exact-output purchase is the amount spent. -/
inductive Decision where
  | denied
  | token (bought sold result : Nat)
  | refund (spent : Nat)
  | eth (sold bought result : Nat)

def choose (i : Input) (x l : Nat) (dir : Direction) (e : Exact)
    (strict : Bool := false) : Nat × Decision :=
  match dir,e with
  | .ethToToken, .input =>
    if (strict = true ∧ x = l) ∨ x < l then (23, .denied) else (42, .token x i.value x)
  | .ethToToken, .output =>
    if (strict = true ∧ i.value = x) ∨ i.value < x then (22, .denied)
    else if i.value = x then (53, .token (read 32 (i.data.drop 4)) x x)
    else (63, .refund x)
  | .tokenToEth, .input =>
    if (strict = true ∧ read 32 (i.data.drop 36) = x) ∨ read 32 (i.data.drop 36) > x then (26, .denied)
    else (46, .eth (read 32 (i.data.drop 4)) x x)
  | .tokenToEth, .output =>
    if (strict = true ∧ read 32 (i.data.drop 36) = x) ∨ read 32 (i.data.drop 36) < x then (26, .denied)
    else (38, .eth x (read 32 (i.data.drop 4)) x)

def Decision.valid (i : Input) : Decision → Prop
  | .denied => True
  | .token n _ _ | .eth n _ _ => n < modulus
  | .refund n => n < i.value

theorem validChoice (i : Input) (x l : Nat) (dir : Direction) (e : Exact) (fit : x < modulus) (strict : Bool := false) :
    Decision.valid i (choose i x l dir e strict).2 := by
  have word : read 32 (i.data.drop 4) < modulus := EVM.read_lt 32 _
  cases dir <;> cases e <;> simp only [choose] <;> split
  all_goals try split
  all_goals simp only [Decision.valid, word, fit]
  omega

def Decision.frame (out : Targets) (reject : Nat) (i : Input) (caller x t : Nat)
    (m : Bytes) : Decision → EVM.Frame
  | .denied => ⟨reject,[x,t],m⟩
  | .token a b z => ⟨out.payToken,[a,b,z,t],m⟩
  | .refund n => ⟨out.refund,[0,caller,i.value-n,0,0,0,0,n,t],m⟩
  | .eth a b z => ⟨out.payEth,[a,b,z,t],m⟩

def landing (out : Targets) (reject : Nat) (i : Input) (caller x l t : Nat) (m : Bytes)
    (dir : Direction) (e : Exact) : Nat × EVM.Frame :=
  let r := choose i x l dir e (out.strict i dir e)
  ((out.rules dir e).extra + r.1,r.2.frame out reject i caller x t m)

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
  simp only [landing,choose,Nat.not_lt_of_ge (Nat.le_of_lt hi), Nat.ne_of_gt hi,
    and_false,or_self,↓reduceIte] at cpu
  refine ⟨?_,by rw [cpu]; rfl,by rw [cpu]; exact aligned,by simp⟩
  rw [opcode,img,cpu]
  exact h.call

/-- Normalize bitwise guard composition without unfolding calldata reads. -/
theorem flagAnd (p q : Prop) [Decidable p] [Decidable q] :
    flag p &&& flag q = flag (p ∧ q) := by
  by_cases hp : p <;> by_cases hq : q <;> simp [flag,hp,hq]

theorem flagOr (p q : Prop) [Decidable p] [Decidable q] :
    flag p ||| flag q = flag (p ∨ q) := by
  by_cases hp : p <;> by_cases hq : q <;> simp [flag,hp,hq]

theorem flagZero (p : Prop) [Decidable p] : flag p = 0 ↔ ¬p := by
  by_cases h : p <;> simp [flag,h]

end FormalEVM.IR.Auto.ServicePriceLimits
