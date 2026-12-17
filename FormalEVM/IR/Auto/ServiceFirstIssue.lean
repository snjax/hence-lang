import FormalEVM.IR.Auto.ServiceSeed
import FormalEVM.IR.Auto.ServicePaymentReturn

/-! Compose a checked registry lookup with a token collector. The collection
    boundary uses the amount from the original calldata and the original
    pool balance, even though a child ran and two storage slots changed. -/
namespace FormalEVM.IR.Auto.ServiceFirstIssue
open EVM World.Execution ServiceSeed
open World hiding Bytes
set_option maxRecDepth 12000
set_option maxHeartbeats 120000

variable {raw : List Nat} {deps : DSL.Service.Imports}
  {code : Bytes} {bad : Nat} {s : Site} {p : Process} {asset target : Address}
  {perform gas removed done ret : Nat}

private theorem returned (q : Process) (target asset : Address) (ret n : Nat) (a : Outcome)
    (rw : q.env.readOnly = false) {tokens} (h : amount (Pure.input q.env) = tokens) :
    let t := Gate.back (StaticRead.finish q target (Exchange.Factory.query asset) [ret] a)
      ret [n] 65
    t.env.readOnly = false ∧ amount (Pure.input t.env) = tokens :=
  ⟨rw,h⟩

private theorem afterWrites (s : Site) (u : Process) (coin : (book u).current 0 = asset.val)
    (rw : u.env.readOnly = false) (locked : Gate.locked u.journal u.env.owner)
    {tokens units : Nat} (amt : amount (Pure.input u.env) = tokens)
    (bal : (snapshot u).balance = units) :
    let b := collecting (minting u s) s
    b.cpu = landing s tokens units b.cpu.memory ∧ (book b).current 0 = asset.val ∧
      b.env.readOnly = false ∧ Gate.locked b.journal b.env.owner := by
  subst tokens units
  exact ⟨rfl,(tokenKept _ _).trans coin,rw,locked⟩

/-- Plug in any verified collector without replaying the registry checks.
    Only the actual child receipt is used to recover the caller frame. -/
theorem continued (seed : Certificate code bad s)
    (img : image p = code) (cpu : p.cpu = ⟨s.first,[],[]⟩)
    (coin : (book p).current 0 = asset.val)
    (factory : (book p).current Market.Find.slot = target.val)
    (j : State) (k : ServiceCharge.Continuation)
    (resume : ∀ b, image b = code →
      b.cpu = landing s (amount (Pure.input p.env)) (snapshot p).balance b.cpu.memory →
      b.cpu.memory.length = 64 → (book b).current 0 = asset.val →
      b.env.readOnly = false → Gate.locked b.journal b.env.owner → eval j b = k b) :
    eval j p = outcome j p s target asset k := by
  rw [seed.eval img cpu coin factory j]
  unfold outcome
  refine ite_congr rfl (fun _ => rfl) fun rw => ?_
  have readWrite : p.env.readOnly = false := Bool.eq_false_iff.mpr rw
  refine congrArg (low j p _) (congrArg (low j (finding p s) _) ?_)
  unfold invoke
  refine ite_congr rfl (fun _ => rfl) fun _ => ite_congr rfl (fun _ => rfl) fun _ => ?_
  refine Option.bind_congr fun a ran => ?_
  cases StaticRead.answer a.exit with
  | none => rfl
  | some n =>
    let q := registryCall p s asset
    let u := StaticRead.finish q target (Exchange.Factory.query asset) [s.registry] a
    let t := Gate.back u s.registry [n] 65
    obtain ⟨same,keep,cash,busy,space⟩ := ServiceSeed.response (p:=p) (asset:=asset) (target:=target) s n ran
    refine congrArg (low j u 65) ?_
    unfold reply
    refine ite_congr rfl (fun _ => ?_) (fun _ => rfl)
    let w := minting t s
    refine congrArg (low j t 24) (congrArg (low j w (bill w).required) ?_)
    obtain ⟨open_,data⟩ := returned q target asset s.registry n a readWrite
      (tokens:=amount (Pure.input p.env)) rfl
    obtain ⟨stack,saved,mode,held⟩ := afterWrites s t ((congrFun keep 0).trans coin)
      open_ busy data cash
    exact resume (collecting w s) (same.trans img) stack space saved mode held

/-- The successful receipt records the two source-bound logs, releases
    the lock and returns the number of units. Both calls and all failures
    retain their ordinary World semantics, including missing child results. -/
def result (raw : List Nat) (deps : DSL.Service.Imports) (code : Bytes)
    (s : Site) (perform gas : Nat) (j : State) (p : Process) (target asset : Address) :=
  let tokens := amount (Pure.input p.env)
  let units := (snapshot p).balance
  outcome j p s target asset fun b =>
    ServiceCharge.outcome j b perform gas s.issued tokens asset [tokens,units]
      (ServiceLiquidityLogs.issueResult raw deps code s.issued tokens units j)

theorem eval (seed : Certificate code bad s)
    (charge : ServiceCharge.Certificate code bad s.collect perform gas)
    (logs : ServiceLiquidityLogs.Certificate raw deps code s.issued removed done ret)
    (img : image p = code) (cpu : p.cpu = ⟨s.first,[],[]⟩)
    (coin : (book p).current 0 = asset.val)
    (factory : (book p).current Market.Find.slot = target.val) (j : State) :
    World.Execution.eval j p = result raw deps code s perform gas j p target asset := by
  refine continued seed img cpu coin factory j _ ?_
  exact fun _ same stack space kept rw _ =>
    ServiceReceipt.issue (tail:=[]) charge logs same stack space
      (read_lt 32 ((Pure.input p.env).data.drop 36)) kept (by decide) rw j

end FormalEVM.IR.Auto.ServiceFirstIssue
