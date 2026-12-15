import FormalEVM.IR.Auto.ServicePaymentResult
import FormalEVM.IR.Auto.ServiceLiquidityExecution
import FormalEVM.Exchange.Observation

/-! Postconditions for successful LP settlements, shared by first and later
    issues. The ABI words, caller, events and their layout come from the same
    run. The model consumes the actual external replies after any earlier reads. -/
namespace FormalEVM.IR.Auto.ServiceLPResult
open EVM World.Execution
open World hiding Bytes
open DSL.Service (Answer Effect)
open DSL.Exchange.Full.Liquidity (collect refund Trace Verdict)
open ServiceLiquidityLogs ServicePaymentResult
set_option maxRecDepth 12000
set_option maxHeartbeats 500000

variable {raw : List Nat} {deps : DSL.Service.Imports} {code : Bytes}
  {reject perform gas issued removed done reply : Nat}
  {j : State} {p : Process} {o : Outcome} {token : Address}
  {tokens minted eth : Nat} {tail : List Nat} {st : DSL.State}

/-- Include source evidence for each log shape, not just the topic hash.
    The standard share Transfer is inherited from the imported service. -/
def Declared (raw : List Nat) (deps : DSL.Service.Imports) (name : String) : Prop :=
  inherited raw deps = true ∧
  ServiceCompletion.declaration (ServiceCompletion.event raw deps name) name = true

theorem declarations (h : Certificate raw deps code issued removed done reply) :
    Declared raw deps "AddLiquidity" ∧ Declared raw deps "RemoveLiquidity" := by
  have facts := h.actual
  simp only [check,issueBlock,removeBlock,Bool.and_eq_true] at facts
  exact ⟨⟨facts.1.1.1.1,facts.1.1.2.1.1.1.1.1⟩,⟨facts.1.1.1.1,facts.1.2.1.1.1.1.1⟩⟩

abbrev Model := List Answer → Trace → Verdict

def Preserved (p : Process) (s : Storage.State) : Prop :=
  s.current = (project p.journal p.env.owner).current

def Committed (live : LP.Scope) (post : DSL.State) (s : Storage.State) : Prop :=
  Exchange.Represents live s post ∧ DSL.Exchange.Valid post ∧ DSL.Exchange.contract.invariant post

/-- Payment postcondition at the entry to collect/refund. Logs before the
    pair are the actual logs committed by the final successful child. -/
def Delivered (raw : List Nat) (deps : DSL.Service.Imports) (p : Process) (o : Outcome)
    (m : Model) (post : DSL.State) (words : List Nat) (name : String)
    (args shares : List Nat) (keep : Storage.State → Prop := Preserved p) : Prop :=
  Declared raw deps name ∧
  o.exit = .returned (words.flatMap (write 32)) ∧
  o.pending.ledger.state.transient p.env.owner 0 = 0 ∧
  keep (project o.pending p.env.owner) ∧
  ∃ answers calls logs,
    Payments p.env.owner p.observations answers calls o.observed logs ∧
    o.pending.ledger.state.logs = logs ++
      [encodeLog p.env.owner ⟨ServiceCompletion.event raw deps name,args⟩,
       encodeLog p.env.owner ⟨transfer,shares⟩] ∧
    ∀ prior, m answers prior = some (⟨.success words,prior ++ calls ++
      [.log name args,.log "Transfer" shares]⟩,post)

private theorem close {m : Model} {name : String} {post : DSL.State}
    {answers : List Answer} {calls : Trace} {args shares words : List Nat} {fee : Nat} {q : Process}
    (declared : Declared raw deps name) (owner : q.env.owner = p.env.owner)
    (state : (project q.journal q.env.owner).current = (project p.journal p.env.owner).current)
    (history : Payments p.env.owner p.observations answers calls q.observations q.journal.ledger.state.logs)
    (model : ∀ prior, m answers prior = some (⟨.success words,prior ++ calls ++
      [.log name args,.log "Transfer" shares]⟩,post))
    (eq : Gate.finalResult j q fee
      (recordedPair q ⟨ServiceCompletion.event raw deps name,args⟩ ⟨transfer,shares⟩)
      (.returned (words.flatMap (write 32))) = some o) (ok : o.exit.success = true) :
    Delivered raw deps p o m post words name args shares := by
  unfold Gate.finalResult at eq
  split at eq
  · cases eq; contradiction
  cases eq
  refine ⟨declared,rfl,?_,?_,_,_,_,history,?_,model⟩
  · change (if p.env.owner = q.env.owner ∧ (0:Nat) = 0 then 0 else _) = 0
    rw [ite_eq_left ⟨owner.symm,rfl⟩]
  · rw [owner] at state
    exact state
  · change (q.journal.ledger.state.logs ++ [encodeLog q.env.owner _]) ++
      [encodeLog q.env.owner _] = _
    rw [owner,List.append_assoc]
    rfl

def Issued (raw : List Nat) (deps : DSL.Service.Imports) (p : Process) (o : Outcome)
    (st : DSL.State) (tokens minted : Nat) (keep : Storage.State → Prop := Preserved p) : Prop :=
  let who := p.env.sender.val
  Delivered raw deps p o
    (collect (Exchange.ambient p.journal p.env) st who tokens minted p.env.readOnly)
    (DSL.LP.mint st who minted) [minted] "AddLiquidity" [who,p.env.value,tokens] [0,who,minted] keep

def Redeemed (raw : List Nat) (deps : DSL.Service.Imports) (p : Process) (o : Outcome)
    (st : DSL.State) (eth tokens : Nat) (keep : Storage.State → Prop := Preserved p) : Prop :=
  let who := p.env.sender.val
  let units := read 32 (p.env.data.drop 4)
  Delivered raw deps p o (refund st who units eth tokens p.env.readOnly)
    (DSL.LP.burn st who units) [eth,tokens] "RemoveLiquidity" [who,eth,tokens] [who,0,units] keep

theorem issue (shared : ServicePayout.Shared code reject perform gas)
    (logs : Certificate raw deps code issued removed done reply)
    (h : Open code p) (asset : DSL.Exchange.token st = token.val) (fit : tokens < modulus)
    (eq : ServiceCharge.outcome j p perform gas issued tokens token tail
      (issueResult raw deps code issued tokens minted j) = some o)
    (ok : o.exit.success = true) : Issued raw deps p o st tokens minted := by
  unfold ServiceCharge.outcome at eq
  split at eq
  · cases eq; contradiction
  obtain ⟨q,step,finish⟩ := ServicePayout.invokeThen_success eq ok
  let b := ServiceCharge.packed p perform issued tokens tail
  have openB : Open code b := h.next _ _
  obtain ⟨hist,same,owner,sender,value,_⟩ :=
    transferred shared openB (r:=ServiceCharge.request p tokens) fit (.nil _) step
  change q.env.sender = p.env.sender at sender
  change q.env.value = p.env.value at value
  unfold issueResult at finish
  rw [sender,value] at finish
  refine close (p:=p) (q:=q) (words:=[minted]) (fee:=issueFee raw deps code issued)
    (j:=j) (declarations logs).1 owner same hist ?_ ?_ ok
  · intro prior
    rw [h.rw]
    simp only [collect,DSL.Exchange.Full.Liquidity.ask,Bool.false_eq_true,↓reduceIte,asset]
    rfl
  · simpa only [List.flatMap_cons,List.flatMap_nil,List.append_nil] using finish

theorem redeem (shared : ServicePayout.Shared code reject perform gas)
    (logs : Certificate raw deps code issued removed done reply)
    (h : Open code p) (asset : DSL.Exchange.token st = token.val) (fit : tokens < modulus)
    (eq : ServicePayEth.sendThen j p p.env.sender eth (eth::tokens::tail)
      (ServiceLiquidityPay.payToken raw deps code perform gas removed eth tokens tail j token) = some o)
    (ok : o.exit.success = true) : Redeemed raw deps p o st eth tokens := by
  let rest := eth::tokens::tail
  obtain ⟨a,ran,paid,_,eq⟩ := ServicePayEth.sendThen_success eq ok
  let b := Send.proceed (Send.finish p p.env.sender eth rest a) rest
  obtain ⟨openB,keep,seen⟩ := sent shared h (.nil _) ran paid rest
  unfold ServiceLiquidityPay.payToken at eq
  dsimp only at eq
  split at eq
  · cases eq; contradiction
  obtain ⟨q,step,finish⟩ := ServicePayout.invokeThen_success eq ok
  have start : Open code (ServiceLiquidityPay.atTransfer b perform removed tokens rest) :=
    openB.next _ _
  obtain ⟨hist,same,owner,sender,_,data⟩ :=
    transferred shared start (r:=.transfer p.env.sender tokens) fit seen step
  change q.env.sender = p.env.sender at sender
  change q.env.data = p.env.data at data
  unfold ServiceLiquidityPay.receipt at finish
  rw [sender,data] at finish
  refine close (p:=p) (q:=q) (words:=[eth,tokens]) (fee:=removeFee raw deps code removed)
    (j:=j) (declarations logs).2 owner (same.trans keep) hist ?_ ?_ ok
  · intro prior
    rw [h.rw]
    simp only [refund,DSL.Exchange.Full.Liquidity.send,DSL.Exchange.Full.Liquidity.ask,
      Bool.false_eq_true,↓reduceIte,asset,List.append_assoc]
    rfl
  · simpa only [List.flatMap_cons,List.flatMap_nil,List.append_nil] using finish

structure Settlements (raw : List Nat) (deps : DSL.Service.Imports) (code : Bytes)
    (perform gas issued removed : Nat) : Prop where
  issuance : ∀ {p : Process} {st : DSL.State} {token : Address}
    {tokens minted : Nat} {tail : List Nat} {j : State} {o : Outcome},
    Open code p → DSL.Exchange.token st = token.val → tokens < modulus →
    ServiceCharge.outcome j p perform gas issued tokens token tail
      (issueResult raw deps code issued tokens minted j) = some o →
    o.exit.success = true → Issued raw deps p o st tokens minted
  withdrawal : ∀ {p : Process} {st : DSL.State} {token : Address}
    {eth tokens : Nat} {tail : List Nat} {j : State} {o : Outcome},
    Open code p → DSL.Exchange.token st = token.val → tokens < modulus →
    ServicePayEth.sendThen j p p.env.sender eth (eth::tokens::tail)
      (ServiceLiquidityPay.payToken raw deps code perform gas removed eth tokens tail j token) = some o →
    o.exit.success = true → Redeemed raw deps p o st eth tokens

theorem certify (shared : ServicePayout.Shared code reject perform gas)
    (logs : Certificate raw deps code issued removed done reply) :
    Settlements raw deps code perform gas issued removed where
  issuance := issue shared logs
  withdrawal := redeem shared logs

variable {frame : EVM.Frame} {t : Storage.State} {post : DSL.State} {live : LP.Scope}
  {k replies : ServiceLPSettlement.Replies} {collectAt refundAt : Nat}

open DSL.Exchange.Full (imports)

/-- Lift unchanged slots over provisional writes. This applies to either side
    of the pool, and exposes the final representation in the same receipt. -/
theorem commit {m : Model} {name : String} {args shares words : List Nat}
    (prep : ServiceLPSettlement.Provisional code p frame t live post k replies)
    (h : Open code p) (eq : replies j p = some o) (ok : o.exit.success = true)
    (resume : ∀ spent, let q := applyStorage p spent frame t
      Open code q → k j q = some o → Delivered raw deps q o m post words name args shares) :
    Delivered raw deps p o m post words name args shares (Committed live post) := by
  obtain ⟨rep,v,inv,spent,need,_,path⟩ := prep
  rw [path j,Market.Exact.low] at eq
  split at eq
  · cases eq; contradiction
  obtain ⟨src,result,free,same,receipt⟩ := resume spent ⟨h.img,h.direct,h.busy,h.rw⟩ eq
  change (project o.pending p.env.owner).current =
    (project (patch p.journal p.env.owner t) p.env.owner).current at same
  rw [project_patch] at same
  exact ⟨src,result,free,⟨rep.same same,v,inv⟩,receipt⟩

theorem Settlements.more (s : Settlements raw imports code perform gas issued removed)
    (prep : ServiceMoreIssue.Payment raw code collectAt issued perform gas token live st p
      tokens minted replies)
    (h : Open code p) (asset : DSL.Exchange.token st = token.val) (fit : tokens < modulus)
    (eq : replies j p = some o) (ok : o.exit.success = true) :
    Issued raw imports p o st tokens minted (Committed live (DSL.LP.mint st p.env.sender.val minted)) := by
  simp only [ServiceMoreIssue.Payment] at prep
  exact commit prep h eq ok fun _ ready done => s.issuance ready asset fit done ok

theorem Settlements.burn (s : Settlements raw imports code perform gas issued removed)
    (prep : ServiceRedemption.Payment raw code refundAt perform gas removed token live st p
      eth tokens replies)
    (h : Open code p) (asset : DSL.Exchange.token st = token.val) (fit : tokens < modulus)
    (eq : replies j p = some o) (ok : o.exit.success = true) :
    Redeemed raw imports p o st eth tokens
      (Committed live (DSL.LP.burn st p.env.sender.val (read 32 (p.env.data.drop 4)))) := by
  simp only [ServiceRedemption.Payment] at prep
  exact commit prep h eq ok fun _ ready done => s.withdrawal ready asset fit done ok

open DSL.Exchange.Full.Liquidity (proportion)
open DSL.LP (supply)
open Market.Liquidity.Replay (Bound)

variable {b : Process} {queryAt n bad priced guardCost testCost funds : Nat}
  {site : ServiceReserve.Site} {gs : List Bound}

/-- For both quote directions extract the two actual, word-sized amounts and
    expose the real continuation, retaining the call's observed prefix. -/
theorem calculated {cost x y units den bonus : Nat} {cont : Process → Nat → Nat → Prop}
    (answer : ServiceQuoteResult.Answer code p token queryAt site (supply st) [] b n)
    (direct : p.env.codeAt = p.env.owner)
    (r : ServiceLPSettlement.Priced b cost bad priced (supply st)
      (proportion x y units den bonus) cont replies)
    (eq : replies j b = some o) (ok : o.exit.success = true) :
    ∃ a d, proportion x y units den bonus = some (a,d) ∧ a < modulus ∧ d < modulus ∧
      ∃ spent, let q := next b spent ⟨priced,[a,d,supply st],b.cpu.memory⟩ b.journal
        Open code q ∧ replies j q = some o ∧ cont q a d := by
  have openB : Open code b :=
    ⟨answer.img,by rw [answer.frame]; exact direct,answer.busy,answer.rw⟩
  unfold ServiceLPSettlement.Priced at r
  cases h : proportion x y units den bonus with
  | none =>
    rw [h] at r
    rw [r j,Gate.rejected] at eq
    split at eq <;> cases eq <;> contradiction
  | some pair =>
    obtain ⟨a,d⟩ := pair
    obtain ⟨wa,wd⟩ := ServiceLPSettlement.widths h
    rw [h] at r
    rw [r.1 j,Market.Exact.low] at eq
    split at eq
    · cases eq; contradiction
    exact ⟨a,d,rfl,wa,wd,_,openB.next _ _,eq,r.2⟩

private theorem rejected {cost : Nat}
    (no : ∀ j, replies j b = Gate.rejected j b cost)
    (paid : replies j b = some o) (ok : o.exit.success = true) : False := by
  rw [no j,Gate.rejected] at paid
  split at paid <;> cases paid <;> contradiction

private theorem admitted {P Q : Prop} [Decidable P] {cost : Nat}
    (guard : if P then Q else ∀ j, replies j b = Gate.rejected j b cost)
    (eq : replies j b = some o) (ok : o.exit.success = true) : P ∧ Q := by
  split at guard
  · exact ⟨by assumption,guard⟩
  · exact False.elim (rejected guard eq ok)

-- Keep the quote symbolic while inferring arguments. Reducing the
-- withdrawal numerator here would expand every byte of an unknown input.
local macro "approve_lp " result:ident ", " quote:ident ", "
    ans:ident ", " direct:ident ", " eq:ident ", " ok:ident " via "
    use:term:arg ", " asset:ident ", " first:term:arg : tactic =>
  `(tactic| (
    intro h
    unfold $result:ident $quote:ident at h
    with_reducible have progress := calculated $ans $direct h $eq $ok
    obtain ⟨x,y,cost,wx,wy,_,ready,paid,guard⟩ := progress
    obtain ⟨pass,prep⟩ := admitted guard paid $ok
    have result := $use prep ready $asset ($first (And.intro wx wy)) paid $ok
    exact ⟨x,y,cost,pass,result⟩))

theorem Settlements.add (s : Settlements raw imports code perform gas issued removed)
    (answer : ServiceQuoteResult.Answer code p token queryAt site (supply st) [] b n)
    (direct : p.env.codeAt = p.env.owner) (asset : DSL.Exchange.token st = token.val)
    (eq : replies j b = some o) (ok : o.exit.success = true) :
    ServiceMoreIssue.Result raw code gs bad priced collectAt issued perform gas
      guardCost testCost token live st p b n replies →
    ∃ x y, ServiceMoreIssue.quote (snapshot p) (supply st) n = some (x,y) ∧
      (gs.all (·.holds (Pure.input p.env) x y) = true ∧ supply st + y < modulus) ∧
      Issued raw imports b o st x y (Committed live (DSL.LP.mint st b.env.sender.val y)) := by
  approve_lp ServiceMoreIssue.Result, ServiceMoreIssue.quote, answer, direct, eq, ok
    via s.more, asset, And.left

theorem Settlements.remove (s : Settlements raw imports code perform gas issued removed)
    (answer : ServiceQuoteResult.Answer code p token queryAt site (supply st) [] b n)
    (direct : p.env.codeAt = p.env.owner) (asset : DSL.Exchange.token st = token.val)
    (eq : replies j b = some o) (ok : o.exit.success = true) :
    ServiceRedemption.Result raw code gs bad priced refundAt perform gas removed
      guardCost testCost funds token live st p b n replies →
    ∃ x y, ServiceRedemption.quote (snapshot p) (supply st) n = some (x,y) ∧
      (gs.all (·.holds (Pure.input p.env) x y) = true ∧
        Token.arg (Pure.input p.env) 4 ≤ DSL.LP.balance st p.env.sender.val) ∧
      Redeemed raw imports b o st x y
        (Committed live (DSL.LP.burn st b.env.sender.val (read 32 (b.env.data.drop 4)))) := by
  approve_lp ServiceRedemption.Result, ServiceRedemption.quote, answer, direct, eq, ok
    via s.burn, asset, And.right

end FormalEVM.IR.Auto.ServiceLPResult
