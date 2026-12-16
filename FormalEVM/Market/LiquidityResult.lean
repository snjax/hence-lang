import FormalEVM.Market.LiquidityPost

/-! A single successful LP execution fixes the getter, response, price,
    share change, payments, event payloads and ABI return. The source methods
    may be renamed and their two-price tests changed. The executable model
    here is the DSL price and payment semantics, with those actual tests. -/
namespace FormalEVM.Market.Replay
open World World.Execution IR IR.Auto DSL.Exchange.Full
open ServiceLiquidityEntry (Method Branch)
open ServiceLPResult (Committed Delivered Declared Model)
open ServiceRouteSource (Reads matchRead)
open DSL.Exchange.Full.Liquidity (proportion collect refund)
open DSL.LP (mint burn supply)
set_option maxRecDepth 16000
set_option maxHeartbeats 600000
attribute [local irreducible] run project EVM.read

variable {actions : List Nat} {boot body : EVM.Bytes} {base total : Nat} {w : Witness}
  {j : State} {f : Frame} {o : Outcome} {live : LP.Scope} {s t : DSL.State}
  {p b : Process} {token : Address} {n : Nat}

/-- A receipt accounts for every nested observation. The initial STATICCALL
    and the later CALLs consume separate, adjacent parts of the same history.
    The DSL consumes the answers from those calls, with no oracle. -/
def LPReceipt (actions : List Nat) (pool : Address) (o : Outcome) (t : DSL.State)
    (req : DSL.Service.Invocation) (n : Nat) (model : Model)
    (words : List Nat) (name : String) (args shares : List Nat) : Prop :=
  let ans := DSL.Service.Answer.abi (.returned n)
  let tr := [DSL.Service.Effect.call req ans]
  Declared actions imports name ∧
  ∃ seen rs calls logs,
    Reads pool [ans] tr seen ∧
    ServicePaymentResult.Payments pool seen rs calls o.observed logs ∧
    o.pending.ledger.state.logs = logs ++
      [encodeLog pool ⟨ServiceCompletion.event actions imports name,args⟩,
       encodeLog pool ⟨ServiceLiquidityLogs.transfer,shares⟩] ∧
    model rs tr = some (⟨.success words,tr ++ calls ++
      [.log name args,.log "Transfer" shares]⟩,t)

private theorem receipt {req : DSL.Service.Invocation} {model : Model}
    {words args shares : List Nat} {name : String} {keep} {pool : Address}
    (owner : b.env.owner = pool)
    (read : Reads pool [.abi (.returned n)] [.call req (.abi (.returned n))] b.observations)
    (bill : Delivered actions imports b o model t words name args shares keep) :
    o.exit = .returned (words.flatMap (EVM.write 32)) ∧
    LPReceipt actions pool o t req n model words name args shares := by
  obtain ⟨decl,out,_,_,rs,calls,logs,paid,events,post⟩ := bill
  rw [owner] at paid events
  exact ⟨out,decl,_,rs,calls,logs,read,paid,events,post _⟩

theorem LPReceipt.blocked {pool req model words name args shares}
    (r : LPReceipt actions pool o t req n model words name args shares) :
    ∀ child ∈ o.observed, Gate.Blocked pool child := by
  obtain ⟨_,seen,_,_,_,read,paid,_⟩ := r
  obtain ⟨_,eq,safe⟩ := paid.blocked
  rw [eq]
  exact fun child mem => (List.mem_append.mp mem).elim (read.blocked child) (safe child)

private theorem reserve {os : List Observation}
    (asset : DSL.Exchange.token s = token.val)
    (h : ServiceReserveHistory.Locked f.owner token [] os n) :
    Reads f.owner [.abi (.returned n)] [.call
      (.abi (DSL.Exchange.token s) 0 Liquidity.balanceOf [f.owner.val] .abi .closed)
      (.abi (.returned n))] os := by
  obtain ⟨logs,eq,splice⟩ := h
  rw [asset,eq,List.nil_append]
  have r := splice .nil
  rw [List.append_nil] at r
  exact r

private theorem registered {seed : ServiceSeed.Site} {factory : Address} {bad : Nat}
    (cert : ServiceSeed.Certificate body bad seed)
    (reg : ServiceSeedResult.Registry p seed factory token b) (img : image p = body)
    (direct : p.env.codeAt = p.env.owner) (empty : p.observations = [])
    (slot : DSL.Exchange.factory s = factory.val) (asset : DSL.Exchange.token s = token.val) :
    Reads p.env.owner [.abi (.returned p.env.owner.val)] [.call
      (.abi (DSL.Exchange.factory s) 0 Liquidity.registry [DSL.Exchange.token s] .abi .closed)
      (.abi (.returned p.env.owner.val))] b.observations := by
  obtain ⟨bound,a,ran,covered,dec,obs⟩ := reg.history cert img direct
  have reply : .abi (.returned p.env.owner.val) = Exchange.Factory.reply a.exit := by
    unfold Exchange.Factory.reply
    unfold StaticRead.answer at dec
    cases eq : Wire.decode .address a.exit <;> rw [eq] at dec <;> simp [StaticRead.value] at dec
    rw [dec]; rfl
  rw [slot,asset,obs,empty,List.nil_append,← List.append_nil (_ :: a.observed)]
  refine Reads.cons ran covered ?_ .nil
  unfold matchRead
  dsimp only
  apply decide_eq_true
  have same : (ServiceSeed.registryCall p seed token).env.owner = p.env.owner := by
    simp only [ServiceSeed.registryCall,Find.readyAt,ServiceSeed.finding,Gate.acquire,
      Gate.write,next,applyStorage]
  exact ⟨rfl,rfl,congrArg (Option.map (fun i : EVM.Input => (i.data,i.value))) bound.1,
    rfl,rfl,rfl,bound.2.2.2.2.trans same,reply⟩

/-- Bind the terms to the original call, independently of the gas remaining
    at the payment site. In particular, a seed returns the pool's balance,
    an addition returns minted shares, and a withdrawal returns both prices. -/
def LPAccounting (actions : List Nat) (w : Witness) (j : State) (f : Frame)
    (s : DSL.State) (o : Outcome) (t : DSL.State) (words : List Nat) (branch : Branch) : Prop :=
  let a := Exchange.ambient j f
  let who := f.sender.val
  let i := Pure.input f
  let req := DSL.Service.Invocation.abi (DSL.Exchange.token s) 0 Liquidity.balanceOf
    [a.self] .abi .closed
  let issue := fun call n x y =>
    words = [y] ∧ t = mint s who y ∧
    LPReceipt actions f.owner o t call n (collect a s who x y f.readOnly)
      words "AddLiquidity" [who,a.value,x] [0,who,y]
  match branch with
  | .seed =>
    supply s = 0 ∧
    issue (.abi (DSL.Exchange.factory s) 0 Liquidity.registry [DSL.Exchange.token s] .abi .closed)
      a.self (Token.arg i 36) a.balance
  | .add =>
    ∃ n x y, proportion n (supply s) a.value (a.balance-a.value) 1 = some (x,y) ∧
      w.adds.all (·.holds i x y) = true ∧ supply s + y < EVM.modulus ∧ issue req n x y
  | .remove =>
    let units := Token.arg i 4
    ∃ n x y, proportion a.balance n units (supply s) 0 = some (x,y) ∧
      w.removes.all (·.holds i x y) = true ∧ units ≤ DSL.LP.balance s who ∧
      words = [x,y] ∧ t = burn s who units ∧
      LPReceipt actions f.owner o t req n (refund s who units x y f.readOnly)
        words "RemoveLiquidity" [who,x,y] [who,0,units]

theorem LPAccounting.blocked {words kind}
    (h : LPAccounting actions w j f s o t words kind) :
    ∀ child ∈ o.observed, Gate.Blocked f.owner child := by
  cases kind
  · exact h.2.2.2.blocked
  · obtain ⟨_,_,_,_,_,_,_,_,bill⟩ := h
    exact bill.blocked
  · obtain ⟨_,_,_,_,_,_,_,_,bill⟩ := h
    exact bill.blocked

private theorem Resize.accounting {kind : Branch}
    (effect : Resize actions w live j f s o t kind)
    (seed : ServiceSeed.Certificate body w.reject w.seedSite)
    (img : j.ledger.code f.codeAt = body) (owner : f.codeAt = f.owner) :
    ∃ words, o.exit = .returned (words.flatMap (EVM.write 32)) ∧
      LPAccounting actions w j f s o t words kind := by
  obtain ⟨_,_,_,p,b,token,frame,snap,empty,asset,env,snapshotB,step⟩ := effect
  have ambient : Exchange.ambient b.journal b.env = Exchange.ambient j f :=
    congrArg ServiceTradeEntry.ambient snapshotB
  have addr : b.env.owner = f.owner := by rw [env]
  have input : Pure.input p.env = Pure.input f := by rw [frame]; rfl
  cases kind with
  | seed =>
    obtain ⟨zero,post,factory,slot,code,reg,paid⟩ := step
    have direct : p.env.codeAt = p.env.owner := by rw [frame]; exact owner
    have read := registered seed reg (code.trans img) direct empty slot asset
    rw [show p.env.owner = f.owner by rw [frame]] at read
    rw [input,snap] at paid
    obtain ⟨out,bill⟩ := receipt addr read paid
    rw [ambient,env] at bill
    refine ⟨_,out,zero,rfl,post,?_⟩
    rw [post]
    exact bill
  | add =>
    obtain ⟨n,x,y,_,locked,quote,guards,post,paid⟩ := step
    rw [snap] at quote
    rw [input] at guards
    obtain ⟨out,bill⟩ := receipt addr (reserve asset locked) paid
    rw [ambient,env] at bill
    refine ⟨_,out,n,x,y,quote,guards.1,guards.2,rfl,post,?_⟩
    rw [post]
    exact bill
  | remove =>
    obtain ⟨n,x,y,_,locked,quote,guards,post,paid⟩ := step
    rw [snap] at quote
    rw [frame] at guards
    obtain ⟨out,bill⟩ := receipt addr (reserve asset locked) paid
    rw [env] at bill
    refine ⟨_,out,n,x,y,quote,guards.1,guards.2,rfl,post,?_⟩
    rw [post]
    exact bill

structure LiquidityResult (actions : List Nat) (w : Witness) (prog : DSL.Service.Program)
    (live : LP.Scope) (j : State) (f : Frame) (s : DSL.State) (o : Outcome) (t : DSL.State)
    (m : Method) (words : List Nat) : Prop where
  issue : Market.Liquidity.Replay.Agrees (prog.method w.issueName)
    (Market.Liquidity.Replay.addEntry w.adds w.issueName w.floor)
  burn : Market.Liquidity.Replay.Agrees (prog.method w.burnName)
    (Market.Liquidity.Replay.removeEntry w.removes w.burnName)
  selected : Region.sig (Pure.input f) = ServiceRoute.tag (m.endpoint w.issueName w.burnName)
  writable : f.readOnly = false
  resize : Resize actions w live j f s o t (m.branch (project j f.owner))
  accounting : LPAccounting actions w j f s o t words (m.branch (project j f.owner))

theorem Checked.liquidityResult {prog : DSL.Service.Program} (h : Checked actions boot body base total w)
    (src : DSL.Service.Translation actions imports prog) (m : Method)
    (img : j.ledger.code f.codeAt = body) (owner : f.codeAt = f.owner)
    (native : Calls.precompile f.codeAt = false)
    (hit : Region.sig (Pure.input f) = ServiceRoute.tag (m.endpoint w.issueName w.burnName))
    (rep : Exchange.Represents live (project j f.owner) s) (valid : DSL.Exchange.Valid s)
    (clean : DSL.Ambient.Clean s) (eth : j.ledger.balance f.owner < EVM.modulus)
    (payment : f.value ≤ j.ledger.balance f.owner) (ran : run j f = some o)
    (ok : o.exit.success = true) :
    ∃ t words, o.exit = .returned (words.flatMap (EVM.write 32)) ∧
      LiquidityResult actions w prog live j f s o t m words ∧
      DSL.Ambient.Clean t ∧ Committed live t (project o.pending f.owner) := by
  obtain ⟨t,effect,blank,next⟩ := h.resize src m img owner native hit rep valid clean eth payment ran ok
  obtain ⟨words,out,money⟩ := effect.accounting h.seed img owner
  obtain ⟨_,parsed,_,issue,burn⟩ := Market.Liquidity.Replay.elaborated h.liquidity.parsed
  rw [← src.unique parsed] at issue burn
  exact ⟨t,words,out,⟨issue,burn,hit,effect.2.1,effect,money⟩,blank,next⟩

end FormalEVM.Market.Replay
