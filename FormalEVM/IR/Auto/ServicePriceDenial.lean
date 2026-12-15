import FormalEVM.IR.Auto.ServiceTradeHistory

/-! Forward replay of a successful reserve response followed by a failed
    price guard. The observed word, the input used by the selector policy
    and the journal restored on failure are shared with the actual call. -/
namespace FormalEVM.IR.Auto.ServicePriceDenial
open World World.Execution ServiceTradeEntry ServiceTradeHistory ServicePriceLimits
open DSL.Exchange.Full
open DSL.Service (Program)
open Market
open ServiceReserve (atQuery)
set_option maxRecDepth 16000
set_option maxHeartbeats 90000

variable {code : EVM.Bytes} {b q : Process} {token to : Address} {query head n : Nat}
  {s : ServiceReserve.Site} {xs : List Nat} {a : Outcome} {j : State}
  {prog : Program} {call : ServiceTradeEntry.Call} {v : Snapshot} {limits : Targets}
  {raw : List Nat} {deps : DSL.Service.Imports}
  {reject exit resume perform gas sendEth collect ethPaid tokenPaid x : Nat}

private theorem preserved {p : Process} {ret : Nat}
    (back : Query.Preserved p q token head ret xs a n) : snapshot q = snapshot p := by
  unfold snapshot
  rw [back.ledger,back.frame]
  rfl

/-- A successful child call alone does not imply the caller can afford
    the return path. Keep its 38-gas boundary explicit for any continuation. -/
theorem answered (img : image b = code)
    (asset : (project b.journal b.env.owner).current 0 = token.val)
    (rw : b.env.readOnly = false) (acquire : 122 ≤ b.env.gas)
    (prepare : Query.fee (atQuery b query s head xs) ≤ (atQuery b query s head xs).env.gas)
    (enough : let r := Query.ready (atQuery b query s head xs)
              StaticRead.fee r token ≤ r.env.gas)
    (depth : (Query.ready (atQuery b query s head xs)).journal.depth + 1 ≤ 1024)
    (ran : run (Query.entry (atQuery b query s head xs) token)
        (Query.child (atQuery b query s head xs) token) = some a)
    (ok : PeerCall.result a.exit = some n)
    (j : State) (k : StaticWord.Continuation) :
    let p := atQuery b query s head xs
    let q := Query.back p token head s.reserve xs a
    ServiceQuoteResult.Answer code b token query s head xs q n ∧
    ServiceQuoteResult.readReserve j b token query s head xs k =
      Market.Exact.low j (Query.finish p token head s.reserve xs a) 38 (k q n) := by
  obtain ⟨back,size,busy⟩ := ServiceReserve.response ran ok
  refine ⟨⟨⟨back.image.trans img,?_,size,back.readOnly.trans rw,?_,?_,back.frame⟩,
    a,ran,ok,rfl,back⟩,?_⟩
  · exact preserved (p := atQuery b query s head xs) back
  · rw [back.owner]; exact busy
  · rw [back.storage]; exact asset
  · simp only [ServiceQuoteResult.readReserve,rw,Bool.false_eq_true,↓reduceIte,
      Nat.not_lt_of_ge acquire,Nat.not_lt_of_ge prepare,Market.Exact.query,
      Nat.not_lt_of_ge enough,gt_iff_lt,Nat.not_lt_of_ge depth,ran,Option.bind_some,
      ok,Option.isSome_some,back.mload]

def choice (limits : Targets) (call : ServiceTradeEntry.Call) (v : Snapshot) (x : Nat) :=
  let t := trade call v
  choose v.input x t.limit t.direction t.exact (policy limits call v)

def cost (limits : Targets) (call : ServiceTradeEntry.Call) (v : Snapshot) (reject exit x : Nat) :=
  let t := trade call v
  ServicePriceInputs.charge reject exit t.direction t.exact (.success x) +
    ((limits.rules t.direction t.exact).extra + (choice limits call v x).1 + 5)

private theorem low_rejected (j : State) (q : Process) (resume g x head : Nat)
    (xs : List Nat) (rest : Nat) :
    Market.Exact.low j q g
      (Gate.rejected j (ServiceQuoteResult.advance q resume g x head xs) rest) =
      Gate.rejected j q (g+rest) := by
  simp only [Market.Exact.low,Gate.rejected,ServiceQuoteResult.advance,next,Nat.sub_sub]
  split <;> split <;> first | rfl | omega | split <;> first | rfl | omega

/-- No lower gas bound is required at the quote or guard. Both exhaustion
    points and the normal REVERT keep exactly the observations of the read. -/
theorem priced_denied (snap : snapshot q = v)
    (price : ServiceQuoteResult.quote v (trade call v).direction (trade call v).exact n = .success x)
    (bad : (choice limits call v x).2 = .denied) :
    let t := trade call v
    ServiceQuoteResult.priced j v t.direction t.exact reject exit resume head xs
      (ServiceSettlement.outcome raw deps code reject limits perform gas sendEth collect ethPaid
        tokenPaid j token to t.direction t.exact t.limit) q n =
      Gate.rejected j q (cost limits call v reject exit x) := by
  intro t
  let g := ServicePriceInputs.charge reject exit t.direction t.exact (.success x)
  let z := ServiceQuoteResult.advance q resume g x head xs
  have inp : Pure.input z.env = v.input := congrArg Snapshot.input snap
  change ServiceQuoteResult.quote v t.direction t.exact n = .success x at price
  simp only [ServiceQuoteResult.priced,price]
  change Market.Exact.low j q g
    (ServiceSettlement.outcome raw deps code reject limits perform gas sendEth collect ethPaid
      tokenPaid j token to t.direction t.exact t.limit z x) = _
  unfold ServiceSettlement.outcome
  rw [inp]
  change Market.Exact.low j q g (ServiceSettlement.settle raw deps code reject limits perform gas
    sendEth collect ethPaid tokenPaid j z token to x
      ((limits.rules t.direction t.exact).extra + (choice limits call v x).1)
      (choice limits call v x).2) = _
  rw [bad]
  exact low_rejected j q resume g x head xs _

/-- The source consumes precisely the successful balance query. There
    cannot be any reply from a payment, log or change of the DSL state. -/
theorem denied (reduced : Reduced limits prog call v) (verified : prog.valid = true)
    (shape : prog.base.contract = DSL.Exchange.contract) (args : Arguments prog call v)
    (valid : (ambient v).Valid) (sender : v.caller < 2^160) (agree : Agrees call v)
    (fit : n < EVM.modulus)
    (price : ServiceQuoteResult.quote v (trade call v).direction (trade call v).exact n = .success x)
    (bad : (choice limits call v x).2 = .denied) :
    ∀ st, DSL.Exchange.token st = token.val → DSL.Ambient.Clean st → DSL.Exchange.Valid st →
      ∀ rs out t, prog.admits (target call) (ambient v) (ServiceTradeHistory.context call v st)
        (.abi (.returned n) :: rs) out t ↔
        rs = [] ∧ out = ⟨.failure .empty,
          [.call (.abi token.val 0 Liquidity.balanceOf [v.owner] .abi .closed) (.abi (.returned n))]⟩ ∧
          t = st := by
  intro st coin clean state rs out t
  rw [reduced.admits verified shape args valid sender clean state]
  have fits : Liquidity.balanceOf.output.fits n = true := decide_eq_true fit
  let dst : Address := ⟨(trade call v).recipient,args.recipient⟩
  have stop : ServiceSettlement.pricedModel limits call v n st =
      ServiceSettlement.interpret v dst st .denied := by
    rw [ServiceSettlement.pricedModel_eq (to := dst) agree rfl price]
    exact congrArg (ServiceSettlement.interpret v dst st) bad
  simp only [model,Liquidity.ask,coin,fits,↓reduceIte,stop,ServiceSettlement.interpret,
    Decision.interpret]
  cases rs <;> simp [Liquidity.stop,eq_comm]

end FormalEVM.IR.Auto.ServicePriceDenial
