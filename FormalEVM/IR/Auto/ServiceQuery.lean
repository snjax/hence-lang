import FormalEVM.IR.Auto.ServiceQuotes
import FormalEVM.World.ReadPath.Ops
import FormalEVM.Market.Request
import FormalEVM.Market.QueryReturn
import FormalEVM.World.GateFinish

/-! Reuse the exchange's ABI invocation and result models without fixing
    a runtime or a PC. All opcode evidence comes from the route certificate. -/
namespace FormalEVM.IR.Auto.ServiceQuotes
open EVM World.Execution
open World hiding Bytes
open Market QuoteReplay
open DSL.Exchange (Direction ordered)
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000

variable {code : Bytes} {pc reply exit : Nat} {plan : Bucket.Plan}
  {p : Process} {token : Address} {r : Route}

/-- Sequence the straight-line fragments using their symbolic opcode evidence.
    In particular jumps require separate proofs of valid destinations. -/
local macro "walk_read " steps:term,+ : tactic =>
  `(tactic| ($[refine ReadPath.first $steps (by decide) ?_]*))

private theorem shift {d : Snapshot} {s : List Nat} {m : Bytes}
    (op : (code[pc]?.getD 0).toNat = 0x1b) (room : s.length < 1024) :
    ReadPath code d ⟨pc,224::0x70a08231::s,m⟩ 3 ⟨pc+1,(0x70a08231 <<< 224)::s,m⟩ :=
  ReadPath.one (by simp only [EVM.step,op]; rfl) (by simp; omega)

private theorem store {d : Snapshot} {s : List Nat} {m : Bytes} {off x : Nat}
    (op : (code[pc]?.getD 0).toNat = 0x52) (room : s.length ≤ 1024) :
    ReadPath code d ⟨pc,off::x::s,m⟩ (3+EVM.expand m off 32)
      ⟨pc+1,s,EVM.put m off (write 32 x)⟩ :=
  ReadPath.one (by simp only [EVM.step,op]) (by simp [room]; omega)

private def atGas (p : Process) (pc : Nat) :=
  {Query.ready p with cpu.pc := pc+23}

private theorem encode (self : Address) (m : Bytes) :
    EVM.put (Query.header m) 4 (write 32 self.val) = Query.payload self m := by
  simp only [EVM.put,write_length,show (write 32 self.val).isEmpty = false from rfl,
    Bool.false_eq_true,↓reduceIte]
  have selector : EVM.slice (Query.header m) 0 4 = write 4 0x70a08231 := rfl
  rw [selector]
  unfold Query.header Query.payload Balance.query
  rw [List.drop_append,write_length,List.drop_drop]
  rfl

private theorem prepare {rejectPC : Nat} (ok : balance code pc reply exit rejectPC = true)
    (gate : Gate.Installed code rejectPC)
    (img : image p = code) (here : p.cpu.pc = pc)
    (width : p.cpu.stack.length ≤ 1018)
    (asset : (project p.journal p.env.owner).current 0 = token.val) :
    Gate.Linear p (Query.fee p) (atGas p pc) ∧
    StaticRead.Site (atGas p pc) token (Balance.query p.env.owner) p.cpu.stack ∧
    StaticRead.WordGuard (image (atGas p pc)) (atGas p pc).cpu.pc rejectPC := by
  simp only [balance,balancePath,Region.sees,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨dest,_⟩,⟨body,_⟩⟩,_⟩,_⟩ := ok
  obtain ⟨⟨a,tag⟩,⟨b,bits⟩,sh,z,m,addr,⟨d,four⟩,w,⟨e,size⟩,off,⟨f,len⟩,key,val,ld,gas,call,
    zero,⟨u,out⟩,rd,lt,lor,⟨t,reject⟩,jump,swap,ret,_⟩ := body
  have img' : image (atGas p pc) = code := img
  have at' : (atGas p pc).cpu.pc = pc+23 := rfl
  refine ⟨?_,?_,?_⟩
  · let xs := p.cpu.stack
    let scratch := p.cpu.memory
    let buf := Query.payload p.env.owner scratch
    let cost := Query.firstFee scratch + 5 + (3 + expand (Query.header scratch) 4 32) + 12
    have tagPath : ReadPath code (snapshot p) ⟨pc,xs,scratch⟩ 12
        ⟨pc+10,0::(0x70a08231 <<< 224)::xs,scratch⟩ := by
      have sel : EVM.methodID DSL.Exchange.query.method.canonical = 0x70a08231 :=
        Market.Request.balanceSelector
      rw [sel] at tag
      walk_read ReadPath.dest dest (by simp [xs]; omega),
        ReadPath.one (Proof.Steps.push4 a tag) (by simp [xs]; omega),
        ReadPath.push1 _ b bits (by simp [xs]; omega),
        shift sh (by simp [xs]; omega), ReadPath.zero z (by simp [xs]; omega)
      exact ReadPath.refl _
    have storeTag : ReadPath code (snapshot p) ⟨pc,xs,scratch⟩ (Query.firstFee scratch)
        ⟨pc+11,xs,Query.header scratch⟩ :=
      tagPath.trans (store m (by simp [xs]; omega))
    have arg : ReadPath code (snapshot p) ⟨pc+11,xs,Query.header scratch⟩ 5
        ⟨pc+14,4::p.env.owner.val::xs,Query.header scratch⟩ := by
      walk_read ReadPath.address addr (by simp [xs]; omega), ReadPath.push1 _ d four (by simp [xs]; omega)
      exact ReadPath.refl _
    have stored := (storeTag.trans arg).trans (store w (by simp [xs]; omega))
    rw [encode] at stored
    have sizes : ReadPath code (snapshot p) ⟨pc+15,xs,buf⟩ 12
        ⟨pc+22,0::0::36::0::32::xs,buf⟩ := by
      walk_read ReadPath.push1 _ e size (by simp [xs]; omega),
        ReadPath.zero off (by simp [xs]; omega), ReadPath.push1 _ f len (by simp [xs]; omega),
        ReadPath.zero key (by simp [xs]; omega), ReadPath.zero val (by simp [xs]; omega)
      exact ReadPath.refl _
    let q := next p cost ⟨pc+22,0::0::36::0::32::xs,buf⟩ p.journal
    have pre : Gate.Linear p cost q := (stored.trans sizes) p img rfl (by rw [←here])
    have read := Region.load (i:=Pure.input q.env) (e:=context q.journal q.env)
      (s:=project q.journal q.env.owner) (k:=0) (xs:=0::36::0::32::xs) (mem:=buf)
      (show ((image q)[pc+22]?.getD 0).toNat = 0x54 by rw [show image q = code from img]; exact ld)
      (by simp [xs]; omega)
    have eq : Query.fee p = cost + Storage.sloadCost ((project p.journal p.env.owner).warm 0) := by
      simp only [Query.fee,Query.lastFee,cost,scratch,expand,show 4+32 = 36 by rfl,show ¬ (32 = 0) by decide,↓reduceIte]
      omega
    have h := pre.trans (Gate.Linear.storage (p:=q) read)
    unfold atGas Query.ready
    rw [eq]
    simpa only [q,applyStorage,next,Nat.sub_sub,xs,buf,scratch] using h
  · refine ⟨?_,?_,?_,?_,?_,width⟩
    · rw [opcode,img',at']; exact gas
    · rw [img',at']
      change (code[pc+23+1]?.getD 0).toNat = 0xfa at call
      cases h : code[pc+23+1]? with
      | none => rw [h] at call; contradiction
      | some x => rw [h] at call; exact congrArg some (UInt8.toNat_inj.mp call)
    · simp only [atGas,Query.ready,applyStorage,asset,Balance.query_length]
    · exact List.take_left
    · change 32 ≤ (Query.payload p.env.owner p.cpu.memory).length
      simp only [Query.payload,List.length_append,Balance.query_length]; omega
  · rw [img',at']
    exact ⟨⟨zero,u,out,rd,lt,lor,t,reject,jump,gate.gate.valid,gate.deny⟩,swap,ret⟩

variable {raw deps ts receiver hs rs routes} {x n : Nat} {a : Outcome}

/-- The identical byte-level query also serves state-changing methods. The
    continuation PC must be valid in this image, regardless of its caller. -/
theorem bufferedInvoke {rejectPC ret : Nat} {xs : List Nat}
    (ok : balance code pc reply exit rejectPC = true) (gate : Gate.Installed code rejectPC)
    (img : image p = code) (here : p.cpu.pc = pc)
    (stack : p.cpu.stack = x::ret::xs)
    (asset : (project p.journal p.env.owner).current 0 = token.val)
    (width : xs.length ≤ 1016) (valid : ret ∈ EVM.jumpdests code) (j : State) :
    eval j p = if p.env.gas < Query.fee p then some ⟨j,.exception,0,p.observations⟩
      else Query.invoke j p token x ret xs := by
  obtain ⟨path,site,guarded⟩ := prepare ok gate img here (by rw [stack]; simp; omega) asset
  split
  · exact path.low (by assumption) j
  next paid =>
    rw [path.paid (Nat.le_of_not_lt paid) j]
    rw [stack] at site
    exact site.returnedWord guarded (by rw [show image (atGas p pc) = code from img]; exact valid) j

set_option linter.unusedVariables false in
theorem invoke {rejectPC ret : Nat} {xs : List Nat}
    (ok : balance code pc reply exit rejectPC = true) (gate : Gate.Installed code rejectPC)
    (img : image p = code) (here : p.cpu.pc = pc) (mem : p.cpu.memory = [])
    (stack : p.cpu.stack = x::ret::xs)
    (asset : (project p.journal p.env.owner).current 0 = token.val)
    (width : xs.length ≤ 1016) (valid : ret ∈ EVM.jumpdests code) (j : State) :
    eval j p = if p.env.gas < Query.fee p then some ⟨j,.exception,0,p.observations⟩
      else Query.invoke j p token x ret xs :=
  bufferedInvoke ok gate img here stack asset width valid j

theorem Certificate.queryAt (h : Certificate raw deps code plan ts receiver hs rs routes pc reply exit)
    (route : r ∈ routes) (img : image p = code) (here : p.cpu.pc = pc) (mem : p.cpu.memory = [])
    (stack : p.cpu.stack = [x,r.resumeAt,reply])
    (asset : (project p.journal p.env.owner).current 0 = token.val) (j : State) :
    eval j p = if p.env.gas < Query.fee p then some ⟨j,.exception,0,p.observations⟩
      else Query.invoke j p token x r.resumeAt [reply] := by
  have proof := (h.paths r route).resume
  simp only [continuation,Bool.and_eq_true,decide_eq_true_eq] at proof
  exact invoke h.query (GatedBucket.installed h.decoded.admission.router.checked)
    img here mem stack asset (by simp) proof.1.1 j

private def left (d : Direction) (eth tokens : Nat) : Nat :=
  match d with | .ethToToken => eth | .tokenToEth => tokens

private def right (d : Direction) (eth tokens : Nat) : Nat :=
  match d with | .ethToToken => tokens | .tokenToEth => eth

private theorem reserves (h : Routed code plan r pc reply exit) (d : Snapshot)
    {m : Bytes} (fits : 0+32 ≤ m.length) (word : EVM.read 32 m = n) :
    ReadPath code d ⟨r.resumeAt,[x,reply],m⟩ 22
      ⟨r.priceAt,[left r.direction d.balance n,right r.direction d.balance n,x,reply],m⟩ := by
  have ok := h.resume
  have valid : r.priceAt ∈ jumpdests code := by
    simp only [continuation,Exchange.Price.check,Bool.and_eq_true,decide_eq_true_eq] at ok
    exact ok.2.1.1.1.1.1
  cases dir : r.direction <;>
    simp only [continuation,dir,List.cons_append,List.nil_append,Region.sees,Bool.and_eq_true,decide_eq_true_eq] at ok
  · obtain ⟨⟨_,dest,z,load,self,⟨push,v⟩,jump,_⟩,_⟩ := ok
    walk_read ReadPath.dest dest (by simp), ReadPath.zero z (by simp),
      ReadPath.load load fits word (by simp), ReadPath.selfbalance self (by simp),
      ReadPath.push2 _ push v (by simp)
    exact ReadPath.jump jump valid (by simp)
  · obtain ⟨⟨_,dest,self,z,load,⟨push,v⟩,jump,_⟩,_⟩ := ok
    walk_read ReadPath.dest dest (by simp), ReadPath.selfbalance self (by simp),
      ReadPath.zero z (by simp), ReadPath.load load fits word (by simp),
      ReadPath.push2 _ push v (by simp)
    exact ReadPath.jump jump valid (by simp)

private theorem respond (ok : balance code pc reply exit (GatedBucket.rejectPC plan) = true)
    {v : Nat} {m : Bytes} (img : image p = code) (cpu : p.cpu = ⟨exit,[v,reply],m⟩)
    (fits : 0+32 ≤ m.length) (j : State) :
    eval j p = Gate.finalResult j p 23 p.journal (.returned (EVM.write 32 v)) := by
  simp only [balance,balancePath,Region.sees,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨_,_,head,z,st,⟨push,size⟩,off,ret,_⟩,dest,swap,jump,_⟩,valid⟩ := ok
  let buf := EVM.put m 0 (EVM.write 32 v)
  have path : ReadPath code (snapshot p) ⟨exit,[v,reply],m⟩ 23 ⟨reply+6,[0,32],buf⟩ := by
    walk_read ReadPath.dest dest (by simp), ReadPath.swap swap (by simp), ReadPath.jump jump valid (by simp),
      ReadPath.dest head (by simp), ReadPath.zero z (by simp),
      ReadPath.one (EVM.storePaid st fits rfl) (by simp),
      ReadPath.push1 _ push size (by simp), ReadPath.zero off (by simp)
    exact ReadPath.refl _
  refine (path p img rfl cpu).returned ?_ j
  change EVM.step (image p) _ ⟨reply+6,[0,32],buf⟩ = _
  rw [img]
  change (code[reply+6]?.getD 0).toNat = 0xf3 at ret
  simp only [EVM.step,ret]
  have shape : buf = EVM.write 32 v ++ m.drop 32 := by
    have ne : EVM.write 32 v ≠ [] := by
      intro h
      have len := EVM.write_length 32 v
      rw [h] at len
      contradiction
    simp [buf,EVM.put,EVM.slice,ne]
  have len : 0+32 ≤ buf.length := by simp [shape]
  rw [EVM.paidMemory len,EVM.sliceTaken len,List.drop_zero,shape]
  have take := List.take_left (l₁ := EVM.write 32 v) (l₂ := m.drop 32)
  rw [EVM.write_length] at take
  rw [take]


/-- Cost and outcome from the resume JUMPDEST. The token reserve is the
    first word actually returned by the child, with no assumption on its code. -/
def priced (j : State) (p : Process) (r : Route) (reject exit eth tokens amount : Nat) :=
  let result := ordered r.direction r.exact eth tokens amount
  let cost := 22 + Exchange.Price.fee reject exit r.exact result
  match result with
  | .failure _ => Gate.rejected j p (cost + 5)
  | .success v => Gate.finalResult j p (cost + 23) p.journal (.returned (EVM.write 32 v))

private theorem finish (ok : balance code pc reply exit (GatedBucket.rejectPC plan) = true)
    (gate : Gate.Installed code (GatedBucket.rejectPC plan))
    (h : Routed code plan r pc reply exit)
    (img : image p = code) (here : p.cpu.pc = r.resumeAt)
    (stack : p.cpu.stack = [x,reply]) (fits : 0+32 ≤ p.cpu.memory.length)
    (word : EVM.read 32 p.cpu.memory = n)
    (wx : x < modulus) (pos : 0 < x)
    (eth : p.journal.ledger.balance p.env.owner < modulus) (j : State) :
    eval j p = priced j p r (GatedBucket.rejectPC plan) exit
      (p.journal.ledger.balance p.env.owner) n x := by
  let d := snapshot p
  let l := left r.direction d.balance n
  let u := right r.direction d.balance n
  have wn : n < modulus := word ▸ EVM.read_lt 32 p.cpu.memory
  have we : d.balance < modulus := eth
  have wl : l < modulus := by unfold l left; split <;> assumption
  have wu : u < modulus := by unfold u right; split <;> assumption
  have result : ordered r.direction r.exact (p.journal.ledger.balance p.env.owner) n x =
      DSL.Exchange.price r.exact l u x := by unfold l u; cases dir : r.direction <;> rfl
  have path := (reserves (x:=x) h d fits word).trans
    (ReadPath.pure (h.pricePath d.input _ l u x wl wu wx pos))
  have line := path p img rfl (by rw [←here,←stack])
  unfold priced
  rw [result]
  cases hr : DSL.Exchange.price r.exact l u x with
  | failure e =>
    rw [hr] at line
    have deny : Gate.Deny (image p) (GatedBucket.rejectPC plan) := img.symm ▸ gate.deny
    refine Gate.Deny.linear (d:=GatedBucket.rejectPC plan) ?_ line rfl ?_ j
    · exact deny
    · simp [Exchange.Price.landing]
  | success v =>
    rw [hr] at line
    refine line.finish ?_
    exact respond ok (by exact img) rfl fits j


/-- Exact model for all budgets, including the real child and the ABI guard.
    The historic helper's gas, messaging and memory functions do not depend
    on its PC. In particular the continuation always uses this route's PCs. -/
def assessment (j : State) (p : Process) (token : Address) (r : Route)
    (x reply exit reject : Nat) : Option Outcome :=
  let q := Query.ready p
  if p.env.gas < Query.fee p then some ⟨j,.exception,0,p.observations⟩
  else if q.env.gas < StaticRead.fee q token then some ⟨j,.exception,0,q.observations⟩
  else if q.journal.depth+1 > 1024 then
    Gate.rejected j (StaticRead.declined q token [x,r.resumeAt,reply]) 32
  else (run (Query.entry p token) (Query.child p token)).bind fun a =>
    let done := Query.finish p token x r.resumeAt [reply] a
    match PeerCall.result a.exit with
    | none => Gate.rejected j done 32
    | some n =>
      if done.env.gas < 38 then some ⟨j,.exception,0,done.observations⟩
      else priced j (Query.back p token x r.resumeAt [reply] a) r reject exit
        (p.journal.ledger.balance p.env.owner) n x

theorem Certificate.fromQuery (h : Certificate raw deps code plan ts receiver hs rs routes pc reply exit)
    (route : r ∈ routes) (img : image p = code) (here : p.cpu.pc = pc) (mem : p.cpu.memory = [])
    (stack : p.cpu.stack = [x,r.resumeAt,reply])
    (asset : (project p.journal p.env.owner).current 0 = token.val)
    (wx : x < modulus) (pos : 0 < x)
    (eth : p.journal.ledger.balance p.env.owner < modulus) (j : State) :
    eval j p = assessment j p token r x reply exit (GatedBucket.rejectPC plan) := by
  rw [h.queryAt route img here mem stack asset]
  unfold assessment Query.invoke
  dsimp only
  split
  · rfl
  split
  · rfl
  split
  · rfl
  cases ran : run (Query.entry p token) (Query.child p token) with
  | none => rfl
  | some o =>
    simp only [Option.bind,Gate.settle]
    cases ok : PeerCall.result o.exit with
    | none => rfl
    | some n =>
      simp only [Option.isSome_some,↓reduceIte]
      have resumed := Query.preserved ran ok x r.resumeAt [reply]
      have result := finish h.query (GatedBucket.installed h.decoded.admission.router.checked)
        (h.paths r route) (resumed.image.trans img) resumed.pc resumed.stack
        (by rw [resumed.size (by rw [mem]; decide)]; decide)
        resumed.mload wx pos (by rw [resumed.balance]; exact eth) j
      rw [resumed.balance] at result
      exact congrArg (fun e => if (Query.finish p token x r.resumeAt [reply] o).env.gas < 38 then
        some ⟨j,.exception,0,(Query.finish p token x r.resumeAt [reply] o).observations⟩ else e) result


/-- Budget through the argument and value checks, excluding the common
    43-gas amount path. -/
def prefixFee (plan : Bucket.Plan) (f : World.Frame) :=
  115 + (GatedBucket.cost plan (Pure.input f) + Bucket.gateCost 36)

def asking (j : State) (f : World.Frame) (plan : Bucket.Plan) (r : Route) (pc reply : Nat) :=
  next (start j f) (prefixFee plan f + 43)
    ⟨pc,[EVM.read 32 (f.data.drop 4),r.resumeAt,reply],[]⟩ j

/-- Whole-frame prediction after matching the selector. No call into the
    token is made on lock, short input, value, zero amount or early OOG. -/
def receipt (j : State) (f : World.Frame) (plan : Bucket.Plan) (token : Address)
    (r : Route) (pc reply exit : Nat) : Option Outcome :=
  if j.ledger.state.transient f.owner 0 = 0 then
    if Region.allowed 36 (Pure.input f) then
      if EVM.read 32 (f.data.drop 4) = 0 then Gate.rejected j (start j f) (prefixFee plan f + 43 + 5)
      else if f.gas < prefixFee plan f + 43 then some ⟨j,.exception,0,[]⟩
      else assessment j (asking j f plan r pc reply) token r (EVM.read 32 (f.data.drop 4))
        reply exit (GatedBucket.rejectPC plan)
    else Gate.rejected j (start j f) (prefixFee plan f + 5)
  else some (Gate.refusal j f.gas)

/-- Along with source, parser and ABI evidence, each certified quotation
    gives a concrete caller result for all frames and all gas budgets. The
    sole external input to the prediction is execution of the ABI request
    itself. Unsupported execution propagates, and a decoded word need not
    represent the token's actual balance. -/
structure Execution (raw : List Nat) (deps : DSL.Service.Imports) (code : Bytes)
    (plan : Bucket.Plan) (ts : ServiceReplay.Targets) (receiver : Nat)
    (hs : List ServiceReplay.Header) (rs : List ServiceReplay.Decoder)
    (routes : List Route) (pc reply exit : Nat) : Prop extends
    Certificate raw deps code plan ts receiver hs rs routes pc reply exit where
  quotes : ∀ (r : Route), r ∈ routes → ∀ (j : State) (f : World.Frame) (token : Address),
    j.ledger.code f.codeAt = code → Calls.precompile f.codeAt = false →
    Region.sig (Pure.input f) = EVM.methodID r.method.toSignature.canonical →
    (project j f.owner).current 0 = token.val → j.ledger.balance f.owner < modulus →
    World.Execution.run j f = receipt j f plan token r pc reply exit
  request : ∀ (p : Process) (token : Address),
    Request.Binds p (Request.read token p.env.owner) (Query.child p token)

theorem Certificate.execution
    (h : Certificate raw deps code plan ts receiver hs rs routes pc reply exit) :
    Execution raw deps code plan ts receiver hs rs routes pc reply exit := by
  refine ⟨h,?_,Request.balance⟩
  intro r route j f token img native hit asset eth
  have arm := h.paths r route
  have router := h.decoded.admission.router.checked
  have gate := GatedBucket.installed router
  unfold receipt
  split
  case isFalse busy =>
    have locked : Gate.Installed (j.ledger.code f.codeAt) (GatedBucket.rejectPC plan) := img.symm ▸ gate
    exact locked.run_locked native busy
  case isTrue free =>
    have chosen := hit.trans arm.selector
    have full := GatedBucket.longEnough router ((GatedBucket.selected router).mpr ⟨arm.member,chosen⟩)
    have pre := GatedBucket.prepend router img free
      ((GatedBucket.enter router arm.member chosen).trans
        (Bucket.guarded arm.gate (GatedBucket.deny router) full))
    have deny : Gate.Deny (j.ledger.code f.codeAt) (GatedBucket.rejectPC plan) := img.symm ▸ gate.deny
    rw [World.Execution.run,native]
    simp only [Bool.false_eq_true,↓reduceIte]
    change eval j (start j f) = _
    split
    case isFalse bad =>
      rw [ite_eq_right bad] at pre
      refine Gate.Deny.linear (d:=GatedBucket.rejectPC plan) ?_ pre rfl (by simp) j
      exact deny
    case isTrue allowed =>
      rw [ite_eq_left allowed] at pre
      let b := next (start j f) (prefixFee plan f) ⟨Bucket.body r.entry.pc 36,[],[]⟩ j
      let x := EVM.read 32 (f.data.drop 4)
      have step : Gate.Linear b 43
          (next b 43 ⟨if x = 0 then GatedBucket.rejectPC plan else pc,[x,r.resumeAt,reply],[]⟩ j) := by
        have path := arm.path (Pure.input b.env) (context b.journal b.env)
          (project b.journal b.env.owner)
        rw [←img] at path
        have step := Gate.Linear.storage (p:=b) path
        simp only [applyStorage,patch_project] at step
        exact step
      have path := pre.trans step
      split
      case isTrue zero =>
        change x = 0 at zero
        rw [ite_eq_left zero] at path
        refine Gate.Deny.linear (d:=GatedBucket.rejectPC plan) ?_ path rfl (by simp) j
        exact deny
      case isFalse pos =>
        change x ≠ 0 at pos
        rw [ite_eq_right pos] at path
        have prefixPath : Gate.Linear (start j f) (prefixFee plan f + 43)
            (asking j f plan r pc reply) := by
          simpa only [b,x,asking,prefixFee,next,Nat.sub_sub] using path
        split
        · exact prefixPath.low (by assumption) j
        next paid =>
          rw [prefixPath.paid (Nat.le_of_not_lt paid) j]
          exact h.fromQuery (p:=asking j f plan r pc reply) route img rfl rfl rfl asset
            (EVM.read_lt 32 _) (Nat.pos_of_ne_zero pos) eth j

end FormalEVM.IR.Auto.ServiceQuotes
