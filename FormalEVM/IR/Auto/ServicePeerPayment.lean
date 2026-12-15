import FormalEVM.IR.Auto.CallWord
import FormalEVM.IR.Auto.ServiceQuery
import FormalEVM.Market.PeerCall

/-! A relocatable payment to the selected peer. Both entry points run
    from the collection return label to the common settlement label.
    A checked first word suffices, with no specification of the peer. -/
namespace FormalEVM.IR.Auto.ServicePeerPayment
open EVM World.Execution
open World hiding Bytes
open Market
open Market.Peer (Mode word)
set_option maxRecDepth 16000
set_option maxHeartbeats 850000

structure Site where
  collected : Nat
  gas : Nat

def site (left right : Site) : Mode → Site
  | .input => left
  | .output _ => right

def endpoint (paid : Nat) : Mode → List Region.Insn
  | .input => [.op 0x5f,.op 0x51,.op 0x90,.lit 1 4,.op 0x35,.lit 2 paid,.op 0x56]
  | .output _ => [.op 0x80,.op 0x91,.op 0x90,.lit 2 paid,.op 0x56]

def pack (c : Bytes) (pc : Nat) (mode : Mode) : Bool :=
  decide ((mode.selector <<< 224) % modulus = mode.selector <<< 224 ∧
    (write 32 (mode.selector <<< 224)).take 4 = write 4 mode.selector) &&
  Region.sees c pc [.op 0x5b,.lit 4 mode.selector,.lit 1 224,.op 0x1b,.op 0x5f,.op 0x52,
    .lit 1 mode.offset,.op 0x35,.lit 1 4,.op 0x52,.lit 1 100,.op 0x35,.lit 1 36,.op 0x52,
    .op (0x82+mode.words.length),.lit 1 68,.op 0x52,.lit 1 32,.op 0x5f,.lit 1 100,.op 0x5f,
    .op (0x84+mode.words.length),.op (0x86+mode.words.length)]

def check (c : Bytes) (reject paid : Nat) (s : Site) (mode : Mode) : Bool :=
  pack c s.collected mode &&
  decide (s.collected ∈ jumpdests c ∧ s.gas = s.collected+35 ∧
    (c[s.gas]?.getD 0).toNat = 0x5a ∧ c[s.gas+1]? = some 0xf1) &&
  Region.sees c (s.gas+2) [.op 0x15,.lit 1 32,.op 0x3d,.op 0x10,.op 0x17,.lit 1 reject,.op 0x57] &&
  Region.sees c (s.gas+11) (endpoint paid mode)

def checks (c : Bytes) (reject paid : Nat) (left right : Site) : Bool :=
  decide (paid ∈ jumpdests c) && check c reject paid left .input &&
    check c reject paid right (.output 0)

structure Certificate (c : Bytes) (reject paid : Nat) (left right : Site) : Prop where
  gate : Gate.Installed c reject
  valid : paid ∈ jumpdests c
  checked : ∀ mode, check c reject paid (site left right mode) mode = true

variable {c : Bytes} {reject paid pc : Nat} {left right s : Site} {mode : Mode}
  {value x : Nat} {peer recipient : Address} {p q : Process}

theorem certify {raw deps plan ts receiver hs rs routes query reply exit}
    (prices : ServiceQuotes.Certificate raw deps c plan ts receiver hs rs routes query reply exit)
    (ok : checks c (GatedBucket.rejectPC plan) paid left right = true) :
    Certificate c (GatedBucket.rejectPC plan) paid left right := by
  simp only [checks,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨valid,a⟩,b⟩ := ok
  refine ⟨GatedBucket.installed prices.decoded.admission.router.checked,valid,?_⟩
  intro m
  cases m
  · exact a
  · exact b

local macro "walk_read " steps:term,+ : tactic =>
  `(tactic| ($[refine ReadPath.first $steps (by decide) ?_]*))

private theorem package (body : pack c pc mode = true) (d : Snapshot) (m : Bytes)
    (value : Nat) (peer recipient : Address) :
    let xs := mode.stack value peer recipient []
    ReadPath c d ⟨pc,xs,m⟩ (mode.cost d.input m)
      ⟨pc+35,peer.val::value::0::100::0::32::xs,mode.data d.input recipient ++ m.drop 100⟩ := by
  simp only [pack,Region.sees,Bool.and_eq_true,decide_eq_true_eq] at body
  obtain ⟨⟨full,prefixEq⟩,dest,⟨a,tag⟩,⟨b,bits⟩,sh,z,st,⟨e,off⟩,ld,⟨f,pos⟩,w,
    ⟨g,src⟩,load,⟨k,dst⟩,save,dup,⟨h,addr⟩,store,⟨o,size⟩,zero,⟨l,len⟩,at0,pay,toPeer,_⟩ := body
  let xs := mode.stack value peer recipient []
  have width : xs.length ≤ 4 := by cases mode <;> simp [xs,Mode.stack,Mode.words]
  have head : Peer.Head c (pc+1) mode.selector mode.offset :=
    ⟨a,tag,b,bits,sh,z,st,⟨e,off,ld,f,pos,w⟩,full,prefixEq⟩
  have arg : Peer.Argument c (pc+17) 100 36 := ⟨g,src,load,k,dst,save⟩
  have first := (ReadPath.dest (d := d) (xs := xs) (m := m) dest (Nat.le_trans width (by decide))).trans
    (ReadPath.pure (head.run d.input m (Nat.le_trans width (by decide))))
  have args := first.trans (ReadPath.pure (arg.run
    (Peer.appendWord (m := m) (front := mode.one d.input) (Peer.first_length _ _)) (Nat.le_trans width (by decide))))
  have address (buf : Bytes) : ReadPath c d ⟨pc+23,xs,buf⟩ 6
      ⟨pc+26,68::recipient.val::xs,buf⟩ := by
    refine ReadPath.first (ReadPath.one (g := 3) (b := ⟨pc+24,recipient.val::xs,buf⟩)
      ?_ (by simp; omega)) (by decide) (ReadPath.push1 _ h addr (by simp; omega))
    simp only [EVM.step,show (c[pc+23]?.getD 0).toNat = _ from dup]
    cases mode <;> rfl
  have last := (args.trans (address _)).trans (ReadPath.pure (Peer.store store
    (Peer.appendWord (m := m) (front := mode.two d.input) (by simp [Mode.two,Mode.one])) (Nat.le_trans width (by decide))))
  refine last.trans (h := 16) ?_
  walk_read ReadPath.push1 _ o size (by omega), ReadPath.zero zero (by simp;omega),
    ReadPath.push1 _ l len (by simp;omega), ReadPath.zero at0 (by simp;omega)
  refine ReadPath.first (ReadPath.one (g := 3)
    (b := ⟨pc+34,value::0::100::0::32::xs,mode.data d.input recipient ++ m.drop 100⟩) ?_ (by simp; omega)) (by decide) ?_
  · simp only [EVM.step,show (c[pc+33]?.getD 0).toNat = _ from pay]
    cases mode <;> rfl
  unfold xs at width
  refine ReadPath.one ?_ (by simp; omega)
  simp only [EVM.step,show (c[pc+34]?.getD 0).toNat = _ from toPeer]
  cases mode <;> rfl

def handoff (i : Input) (value x : Nat) (peer recipient : Address) : Mode → List Nat
  | .input => [word i 4,value,x,peer.val,recipient.val]
  | .output sold => [sold,value,sold,peer.val,recipient.val]

def charge : Mode → Nat
  | .input => 25
  | .output _ => 20

private theorem resumePath (tail : Region.sees c pc (endpoint paid mode) = true)
    (valid : paid ∈ jumpdests c) (d : Snapshot) (m : Bytes)
    (room : 32 ≤ m.length) (reply : read 32 m = x)
    (value : Nat) (peer recipient : Address) :
    ReadPath c d ⟨pc,mode.stack value peer recipient [],m⟩ (charge mode)
      ⟨paid,handoff d.input value x peer recipient mode,m⟩ := by
  cases mode <;> simp only [endpoint,Region.sees,Bool.and_eq_true,decide_eq_true_eq] at tail
  · obtain ⟨at0,load,swap,⟨p,off⟩,arg,⟨push,target⟩,jump,_⟩ := tail
    simp only [Mode.stack,Mode.words,List.nil_append,charge,handoff,word]
    walk_read ReadPath.zero at0 (by simp), ReadPath.load (off := 0) load room reply (by simp),
      ReadPath.swap swap (by simp), ReadPath.push1 _ p off (by simp), ReadPath.arg arg (by simp),
      ReadPath.push2 _ push target (by simp)
    exact ReadPath.jump jump valid (by simp)
  · rename_i sold
    obtain ⟨dup,swap2,swap,⟨push,target⟩,jump,_⟩ := tail
    simp only [Mode.stack,Mode.words,List.cons_append,List.nil_append,charge,handoff]
    walk_read ReadPath.dup1 dup (by simp)
    refine ReadPath.first (ReadPath.one (g := 3)
      (b := ⟨pc+2,[value,sold,sold,peer.val,recipient.val],m⟩)
      (by simp only [EVM.step,swap2]; rfl) (by simp)) (by decide) ?_
    walk_read ReadPath.swap swap (by simp), ReadPath.push2 _ push target (by simp)
    exact ReadPath.jump jump valid (by simp)


def ready (p : Process) (s : Site) (mode : Mode) (value : Nat) (peer recipient : Address) :=
  let i := Pure.input p.env
  next p (mode.cost i p.cpu.memory)
    ⟨s.gas,peer.val::value::0::100::0::32::mode.stack value peer recipient [],
      mode.data i recipient ++ p.cpu.memory.drop 100⟩ p.journal

theorem request (p : Process) (s : Site) (mode : Mode) (value : Nat) (peer recipient : Address) :
    let q := ready p s mode value peer recipient
    Request.Binds q (mode.request p value peer recipient)
      (PeerCall.child q peer value (mode.data (Pure.input p.env) recipient)) :=
  Request.peer mode (ready p s mode value peer recipient) value peer recipient

theorem prepared (ok : check c reject paid s mode = true) (gate : Gate.Installed c reject)
    (img : image p = c) (here : p.cpu.pc = s.collected)
    (stack : p.cpu.stack = mode.stack value peer recipient []) :
    let q := ready p s mode value peer recipient
    Gate.Linear p (mode.cost (Pure.input p.env) p.cpu.memory) q ∧
    PeerCall.Site q peer value (mode.data (Pure.input p.env) recipient)
      (mode.stack value peer recipient []) ∧ PeerCall.Guard (image q) q.cpu.pc reject := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨body,_,aligned,op,call⟩,guard⟩,_⟩ := ok
  simp only [Region.sees,Bool.and_eq_true,decide_eq_true_eq] at guard
  obtain ⟨test,⟨pu,n⟩,rd,lt,lor,⟨pr,addr⟩,j,_⟩ := guard
  intro q
  have same : image q = c := img
  have pc : q.cpu.pc = s.gas := rfl
  refine ⟨?_,⟨?_,?_,?_,?_,?_,?_⟩,?_⟩
  · have path := package body (snapshot p) p.cpu.memory value peer recipient
    rw [←aligned] at path
    exact path p img rfl (by rw [←here,←stack])
  · rw [opcode,same,pc]; exact op
  · rw [same,pc]; exact call
  · simp only [q,ready,next,Mode.length]
  · exact List.take_left
  · simp only [q,ready,next,List.length_append,Mode.length]; omega
  · cases mode <;> simp [Mode.stack,Mode.words]
  · rw [same,pc]
    exact ⟨test,pu,n,rd,lt,lor,pr,addr,j,gate.gate.valid,gate.deny⟩

def continuation (j : State) (paid : Nat) (mode : Mode) (value : Nat) (peer recipient : Address) :
    StaticWord.Continuation := fun p x =>
  if p.env.gas < charge mode then some ⟨j,.exception,0,p.observations⟩
  else eval j (next p (charge mode)
    ⟨paid,handoff (Pure.input p.env) value x peer recipient mode,p.cpu.memory⟩ p.journal)

theorem resumeAt (ok : check c reject paid s mode = true) (valid : paid ∈ jumpdests c)
    (img : image q = c) (here : q.cpu.pc = s.gas)
    (reply : CallWord.Received q p (mode.stack value peer recipient []) x) (j : State) :
    eval j p = continuation j paid mode value peer recipient p x := by
  simp only [check,Bool.and_eq_true] at ok
  have path := resumePath ok.2 valid (snapshot p) p.cpu.memory reply.room reply.mload
    value peer recipient p (reply.code.trans img) rfl (by rw [←here,←reply.pc,←reply.stack])
  unfold continuation
  split
  · exact path.low (by assumption) j
  · exact path.paid (Nat.le_of_not_lt (by assumption)) j

def outcome (j : State) (p : Process) (s : Site) (paid : Nat) (mode : Mode) (value : Nat)
    (peer recipient : Address) :=
  let q := ready p s mode value peer recipient
  if p.env.gas < mode.cost (Pure.input p.env) p.cpu.memory then some ⟨j,.exception,0,p.observations⟩
  else CallWord.invoke j q peer value (mode.data (Pure.input p.env) recipient)
    (mode.stack value peer recipient []) (continuation j paid mode value peer recipient)

/-- Includes a declined or failed call, a short answer, exceptional gas
    paths, and an unsupported nested run. Only a complete successful reply
    reaches the settlement label, with its real journal and remaining gas. -/
theorem Certificate.eval (h : Certificate c reject paid left right)
    (mode : Mode) (img : image p = c) (here : p.cpu.pc = (site left right mode).collected)
    (stack : p.cpu.stack = mode.stack value peer recipient []) (j : State) :
    eval j p = outcome j p (site left right mode) paid mode value peer recipient := by
  obtain ⟨path,call,guard⟩ := prepared (h.checked mode) h.gate img here stack
  unfold outcome
  dsimp only
  split
  · exact path.low (by assumption) j
  next enough =>
    rw [path.paid (Nat.le_of_not_lt enough) j]
    exact CallWord.checked call guard j _ fun _ _ reply =>
      resumeAt (q := ready p (site left right mode) mode value peer recipient)
        (h.checked mode) h.valid img rfl reply j

theorem Certificate.blocked (h : Certificate c reject paid left right)
    (owner : p.journal.ledger.code p.env.owner = c) (busy : Gate.locked p.journal p.env.owner)
    {a : Outcome} (mode : Mode) (value : Nat) (peer recipient : Address)
    (ran : let q := ready p (site left right mode) mode value peer recipient
           run (PeerCall.entry q peer value)
             (PeerCall.child q peer value (mode.data (Pure.input p.env) recipient)) = some a) :
    let q := ready p (site left right mode) mode value peer recipient
    let child := PeerCall.child q peer value (mode.data (Pure.input p.env) recipient)
    Gate.Covered p.env.owner (PeerCall.entry q peer value) child a ∧
    ∀ o ∈ (⟨.call value,child,a.exit,a.gasLeft⟩ :: a.observed), Gate.Blocked p.env.owner o :=
  CallWord.blocked (reject := reject) (q := ready p (site left right mode) mode value peer recipient)
    (by change Gate.Installed (p.journal.ledger.code p.env.owner) _; rw [owner]; exact h.gate)
    busy ran

end FormalEVM.IR.Auto.ServicePeerPayment
