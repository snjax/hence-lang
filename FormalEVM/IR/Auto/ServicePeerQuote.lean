import FormalEVM.IR.Auto.StaticWord
import FormalEVM.IR.Auto.ServiceQuery
import FormalEVM.Market.PeerQuote

/-! Check the external quotation and its handoff to the shared reserve
    reader. Both calls execute the installed code. A returned word, including
    zero, conveys no assumption about the peer's economic behaviour. -/
namespace FormalEVM.IR.Auto.ServicePeerQuote
open EVM World.Execution
open World hiding Bytes
open Market
set_option maxRecDepth 16000
set_option maxHeartbeats 900000

def check (code : Bytes) (query reject start gas resume : Nat) : Bool :=
  Region.sees code start [.lit 4 0x59e94862,.lit 1 224,.op 0x1b,.op 0x5f,.op 0x52,
    .lit 1 4,.op 0x35,.lit 1 4,.op 0x52,.lit 1 32,.op 0x5f,.lit 1 36,.op 0x5f,.op 0x84] &&
  decide (gas = start+23 ∧ (code[gas]?.getD 0).toNat = 0x5a ∧ code[gas+1]? = some 0xfa) &&
  Region.sees code (gas+2) [.op 0x15,.lit 1 32,.op 0x3d,.op 0x10,.op 0x17,
    .lit 1 reject,.op 0x57,.op 0x5f,.op 0x51,.lit 2 resume,.op 0x90,.lit 2 query,.op 0x56] &&
  decide (resume = gas+21 ∧ resume ∈ jumpdests code ∧ query ∈ jumpdests code)

structure Certificate (code : Bytes) (query reject start gas resume : Nat) : Prop where
  gate : Gate.Installed code reject
  balance : ∃ reply exit, ServiceQuotes.balance code query reply exit reject = true
  aligned : resume = gas+21
  valid : resume ∈ jumpdests code
  pack : ∀ (d : Snapshot) (peer recipient : Address) (m : Bytes),
    ReadPath code d ⟨start,[peer.val,recipient.val],m⟩ (Peer.Quote.cost m)
      ⟨gas,[peer.val,0,36,0,32,peer.val,recipient.val],Peer.quoteData d.input ++ m.drop 36⟩
  op : (code[gas]?.getD 0).toNat = 0x5a
  call : code[gas+1]? = some 0xfa
  guard : PeerCall.Guard code gas reject
  handoff : ∀ (d : Snapshot) (x : Nat) (xs : List Nat) (m : Bytes),
    xs.length ≤ 1016 → 32 ≤ m.length → read 32 m = x →
    ReadPath code d ⟨gas+11,xs,m⟩ 22 ⟨query,x::resume::xs,m⟩

variable {code : Bytes} {query reject start gas resume : Nat}

local macro "walk_read " steps:term,+ : tactic =>
  `(tactic| ($[refine ReadPath.first $steps (by decide) ?_]*))

theorem certify {raw deps plan ts receiver hs rs routes reply exit}
    (prices : ServiceQuotes.Certificate raw deps code plan ts receiver hs rs routes query reply exit)
    (ok : check code query (GatedBucket.rejectPC plan) start gas resume = true) :
    Certificate code query (GatedBucket.rejectPC plan) start gas resume := by
  simp only [check,Region.sees,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨body,offset,op,call⟩,tail⟩,aligned,valid,dest⟩ := ok
  obtain ⟨⟨a,tag⟩,⟨b,bits⟩,sh,z,m,⟨e,four⟩,ld,⟨f,pos⟩,w,⟨g,size⟩,zero,⟨k,len⟩,off,dup,_⟩ := body
  obtain ⟨test,⟨pu,n⟩,rd,lt,lor,⟨pr,addr⟩,j,at0,load,⟨ret,rv⟩,swap,⟨t,qv⟩,jump,_⟩ := tail
  have gate := GatedBucket.installed prices.decoded.admission.router.checked
  refine ⟨gate,⟨_,_,prices.query⟩,aligned,valid,?_,op,call,
    ⟨test,pu,n,rd,lt,lor,pr,addr,j,gate.gate.valid,gate.deny⟩,?_⟩
  · intro d peer recipient buf
    have header : Peer.Head code start 0x59e94862 4 :=
      ⟨a,tag,b,bits,sh,z,m,⟨e,four,ld,f,pos,w⟩,rfl,rfl⟩
    rw [offset]
    refine (ReadPath.pure (header.run d.input buf (s := [peer.val,recipient.val]) (by simp))).trans
      (h := 13) ?_
    walk_read ReadPath.push1 _ g size (by simp), ReadPath.zero zero (by simp),
      ReadPath.push1 _ k len (by simp), ReadPath.zero off (by simp)
    exact ReadPath.dup5 dup (by simp)
  · intro d x xs buf room fits word
    walk_read ReadPath.zero at0 (by simp; omega), ReadPath.load (off := 0) load fits word (by omega),
      ReadPath.push2 _ ret rv (by simp; omega), ReadPath.swap swap (by simp; omega),
      ReadPath.push2 _ t qv (by simp; omega)
    exact ReadPath.jump jump dest (by simp; omega)

def ready (p : Process) (gas : Nat) (peer recipient : Address) :=
  next p (Peer.Quote.cost p.cpu.memory)
    ⟨gas,[peer.val,0,36,0,32,peer.val,recipient.val],Peer.quoteData (Pure.input p.env) ++ p.cpu.memory.drop 36⟩
    p.journal

variable {p q : Process} {peer recipient token : Address} {a : Outcome} {n : Nat}

theorem Certificate.prepared (h : Certificate code query reject start gas resume)
    (img : image p = code) (here : p.cpu.pc = start)
    (stack : p.cpu.stack = [peer.val,recipient.val]) :
    let q := ready p gas peer recipient
    Gate.Linear p (Peer.Quote.cost p.cpu.memory) q ∧
    StaticRead.Site q peer (Peer.quoteData (Pure.input q.env)) [peer.val,recipient.val] := by
  let q := ready p gas peer recipient
  have same : image q = code := img
  have pos : q.cpu.pc = gas := rfl
  refine ⟨h.pack (snapshot p) peer recipient p.cpu.memory p img rfl (by rw [←here,←stack]),
    ?_,?_,?_,?_,?_,by simp⟩
  · change opcode q = _
    rw [opcode,same,pos]; exact h.op
  · change (image q)[q.cpu.pc+1]? = _
    rw [same,pos]; exact h.call
  · simp only [ready,next,Peer.quoteLength]
  · exact List.take_left
  · simp only [ready,next,List.length_append,Peer.quoteLength]; omega

theorem request (p : Process) (gas : Nat) (peer recipient : Address) :
    let q := ready p gas peer recipient
    Request.Binds q (Peer.quoteRequest p peer)
      (StaticRead.child q peer (Peer.quoteData (Pure.input p.env))) :=
  Request.quote (ready p gas peer recipient) peer

def atQuery (p : Process) (query resume : Nat) (x : Nat) (xs : List Nat) :=
  next p 22 ⟨query,x::resume::xs,p.cpu.memory⟩ p.journal

def continuation (j : State) (token : Address) (query resume : Nat) (xs : List Nat) :
    StaticWord.Continuation := fun p x =>
  let b := atQuery p query resume x xs
  if p.env.gas < 22 then some ⟨j,.exception,0,p.observations⟩
  else if b.env.gas < Query.fee b then some ⟨j,.exception,0,b.observations⟩
  else Query.invoke j b token x resume xs

theorem Certificate.resumeAt (h : Certificate code query reject start gas resume)
    {xs : List Nat} (img : image q = code) (here : q.cpu.pc = gas)
    (asset : (project q.journal q.env.owner).current 0 = token.val)
    (width : xs.length ≤ 1016) (ok : StaticWord.Received q p xs n) (j : State) :
    eval j p = continuation j token query resume xs p n := by
  have same : image p = code := by rw [image,ok.ledger,ok.frame]; exact img
  have slot : (project p.journal p.env.owner).current 0 = token.val := by
    rw [project,ok.ledger,ok.frame]; exact asset
  have path : Gate.Linear p 22 (atQuery p query resume n xs) := by
    apply h.handoff (snapshot p) n xs p.cpu.memory width ok.room ok.mload p same rfl
    rw [←here,←ok.pc,←ok.stack]
  unfold continuation
  dsimp only
  split
  · exact path.low (by assumption) j
  next paid =>
    rw [path.paid (Nat.le_of_not_lt paid) j]
    obtain ⟨_,_,balance⟩ := h.balance
    exact ServiceQuotes.bufferedInvoke (p := atQuery p query resume n xs)
      balance h.gate same rfl rfl slot width h.valid j

/-- Exact two-call execution to the reserve continuation. Unsupported
    external code propagates through Option.bind on either invocation. -/
def outcome (j : State) (p : Process) (query gas resume : Nat) (peer recipient token : Address) :=
  let q := ready p gas peer recipient
  let xs := [peer.val,recipient.val]
  if p.env.gas < Peer.Quote.cost p.cpu.memory then some ⟨j,.exception,0,p.observations⟩
  else StaticWord.invoke j q peer (Peer.quoteData (Pure.input p.env)) xs
    (continuation j token query resume xs)

theorem Certificate.eval (h : Certificate code query reject start gas resume)
    (img : image p = code) (here : p.cpu.pc = start)
    (stack : p.cpu.stack = [peer.val,recipient.val])
    (asset : (project p.journal p.env.owner).current 0 = token.val) (j : State) :
    eval j p = outcome j p query gas resume peer recipient token := by
  obtain ⟨path,site⟩ := h.prepared img here stack
  let q := ready p gas peer recipient
  have same : image q = code := img
  have pos : q.cpu.pc = gas := rfl
  have g : PeerCall.Guard (image q) q.cpu.pc reject := by rw [same,pos]; exact h.guard
  unfold outcome
  dsimp only
  split
  · exact path.low (by assumption) j
  next paid =>
    rw [path.paid (Nat.le_of_not_lt paid) j]
    exact StaticWord.checked site g j (continuation j token query resume [peer.val,recipient.val])
      fun _ _ ok => h.resumeAt same pos asset (by simp) ok j

theorem Certificate.blocked (h : Certificate code query reject start gas resume)
    (owner : p.journal.ledger.code p.env.owner = code)
    (busy : Gate.locked p.journal p.env.owner)
    (ran : run (StaticRead.entry (ready p gas peer recipient) peer)
      (StaticRead.child (ready p gas peer recipient) peer (Peer.quoteData (Pure.input p.env))) = some a) :
    let q := ready p gas peer recipient
    let child := StaticRead.child q peer (Peer.quoteData (Pure.input p.env))
    Gate.Covered p.env.owner (StaticRead.entry q peer) child a ∧
    ∀ o ∈ (⟨.staticCall,child,a.exit,a.gasLeft⟩ :: a.observed),
      Gate.Blocked p.env.owner o :=
  StaticWord.blocked (reject := reject) (q := ready p gas peer recipient)
    (by change Gate.Installed (p.journal.ledger.code p.env.owner) _; rw [owner]; exact h.gate)
    busy ran

end FormalEVM.IR.Auto.ServicePeerQuote
