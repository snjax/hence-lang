import FormalEVM.IR.Auto.ServiceCompletion

/-! Check LP receipts after the last successful payment. The pool event layout
    is read from the source and the inherited share event from its imports. -/
namespace FormalEVM.IR.Auto.ServiceLiquidityLogs
open EVM World.Execution ServiceEmit
open World hiding Bytes
open ServiceCompletion (declaration normal doneValid space finish)
set_option maxHeartbeats 950000
set_option maxRecDepth 10000

def transfer : DSL.Event := ⟨"Transfer",[.address,.address,.uint],[true,true,false]⟩

def inherited (raw : List Nat) (deps : DSL.Service.Imports) :=
  match DSL.Service.parse raw deps with
  | .error _ => false
  | .ok p => decide (transfer ∈ p.base.contract.events)

def units (c : Bytes) (pc : Nat) := (scan c (eventTag transfer) [] 2 32 pc).ok

def pair (c : Bytes) (pc : Nat) :=
  Region.sees c pc [.op 0x5f,.op 0x5f,.op 0x5d,.op 0x5f,.op 0x52,
    .lit 1 32,.op 0x52,.lit 1 64,.op 0x5f,.op 0xf3]

def issueBlock (c : Bytes) (pc done : Nat) (ev : DSL.Event) :=
  let log := block c (pc+3) ev
  declaration ev "AddLiquidity" && Region.sees c pc [.op 0x5b,.op 0x34,.op 0x33] &&
  log.ok && Region.sees c log.stop [.op 0x80,.op 0x5f,.op 0x52,.op 0x33,.op 0x5f] &&
  units c (log.stop+5) && Region.sees c (log.stop+5+37) [.lit 2 done,.op 0x56]

def removeBlock (c : Bytes) (pc : Nat) (ev : DSL.Event) :=
  let log := block c (pc+4) ev
  declaration ev "RemoveLiquidity" && Region.sees c pc [.op 0x5b,.op 0x81,.op 0x81,.op 0x33] &&
  log.ok && Region.sees c log.stop [.lit 1 4,.op 0x35,.op 0x5f,.op 0x52,.op 0x5f,.op 0x33] &&
  units c (log.stop+7) && pair c (log.stop+7+37)

def issueFee (raw : List Nat) (deps : DSL.Service.Imports) (code : Bytes) (issued : Nat) :=
  5 + (block code (issued+3) (ServiceCompletion.event raw deps "AddLiquidity")).fee + 12 + 1764 + 11 + 127

def removeFee (raw : List Nat) (deps : DSL.Service.Imports) (code : Bytes) (removed : Nat) :=
  9 + (block code (removed+4) (ServiceCompletion.event raw deps "RemoveLiquidity")).fee + 15 + 1764 + 120

def check (raw : List Nat) (deps : DSL.Service.Imports) (c : Bytes)
    (issued removed done reply : Nat) :=
  inherited raw deps && normal c done reply &&
  issueBlock c issued done (ServiceCompletion.event raw deps "AddLiquidity") &&
  removeBlock c removed (ServiceCompletion.event raw deps "RemoveLiquidity") &&
  decide (issued ∈ jumpdests c ∧ removed ∈ jumpdests c)

structure Certificate (raw : List Nat) (deps : DSL.Service.Imports) (code : Bytes)
    (issued removed done reply : Nat) : Prop where
  actual : check raw deps code issued removed done reply = true

variable {raw : List Nat} {deps : DSL.Service.Imports} {code : Bytes}
  {issued removed done reply pc : Nat} {p : Process}
  {m : Bytes} {eth tokens minted : Nat} {xs : List Nat}

theorem Certificate.destinations
    (h : Certificate raw deps code issued removed done reply) :
    issued ∈ jumpdests code ∧ removed ∈ jumpdests code :=
  of_decide_eq_true (Bool.and_eq_true_iff.mp h.actual).2

local macro "walk " steps:term,+ : tactic =>
  `(tactic| ($[refine ReadPath.first $steps (by decide) ?_]*))

theorem unitsPath {a b n : Nat} {tail : Bytes} (ok : units code pc = true)
    (img : image p = code) (cpu : p.cpu = ⟨pc,a::b::xs,write 32 n ++ tail⟩)
    (room : xs.length ≤ 1019) (rw : p.env.readOnly = false) :
    Gate.Linear p 1764 (next p 1764 ⟨pc+37,xs,write 32 n ++ tail⟩
      (recorded p ⟨transfer,[a,b,n]⟩)) := by
  have h := prepared (ts:=[a,b]) (xs:=xs) (front:=write 32 n) (tail:=tail)
    (item:=⟨transfer,[a,b,n]⟩) (pc:=pc) (by rw [write_length]; exact ok) rfl
    (by change write 32 n ++ [] = _; simp) (by simp;omega) rw img cpu
  simpa only [List.length_cons,List.length_nil,write_length] using! h

/-- Release and return two words, without assumptions on scratch contents. -/
theorem finishPair (ok : pair code pc = true)
    (img : image p = code) (cpu : p.cpu = ⟨pc,eth::tokens::xs,m⟩)
    (fits : 64 ≤ m.length) (room : xs.length ≤ 1020)
    (rw : p.env.readOnly = false) (j : State) :
    eval j p = Gate.finalResult j p 120 (writeTransient p.journal p.env.owner 0 0)
      (.returned (write 32 eth ++ write 32 tokens)) := by
  simp only [pair,Region.sees,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨z,k,w,off,a,⟨size,n⟩,b,⟨len,num⟩,zero,ret,_⟩ := ok
  have release : Gate.Release (image p) p.cpu.pc := by rw [img,cpu]; exact ⟨z,k,w⟩
  have clear := release.path_rw (by rw [cpu];simp;omega) rw
  let buf := write 32 eth ++ m.drop 32
  let data := write 32 eth ++ write 32 tokens
  let dst := data ++ m.drop (32+32)
  have fst : put m 0 (write 32 eth) = buf := by
    simpa using putPrefix (x:=eth) (left:=[]) (m:=m) (off:=0) rfl (by omega)
  have snd : put buf 32 (write 32 tokens) = dst := putPrefix (write_length 32 eth) fits
  have enough : 32+32 ≤ buf.length := by simp [buf]; omega
  have path : ReadPath code (snapshot (Gate.release p)) ⟨pc+3,eth::tokens::xs,m⟩ 16
      ⟨pc+11,0::64::xs,dst⟩ := by
    walk ReadPath.zero off (by simp;omega), ReadPath.one (storePaid a (by omega) fst) (by simp;omega),
      ReadPath.push1 _ size n (by simp;omega), ReadPath.one (storePaid b enough snd) (by simp;omega),
      ReadPath.push1 _ len num (by omega), ReadPath.zero zero (by simp;omega)
    exact ReadPath.refl _
  have endPath := clear.trans (path (Gate.release p) img rfl
    (by change {p.cpu with pc := p.cpu.pc+3} = _; rw [cpu]))
  refine endPath.returned ?_ j
  change EVM.step (image p) _ ⟨pc+11,0::64::xs,dst⟩ = _
  rw [img]
  change (code[pc+11]?.getD 0).toNat = 0xf3 at ret
  simp only [EVM.step,ret]
  have sizeData : data.length = 64 := by simp [data]
  have sizeDst : 0+64 ≤ dst.length := by simp [dst,sizeData]
  have take := List.take_left (l₁:=data) (l₂:=m.drop (32+32))
  rw [sizeData] at take
  rw [paidMemory sizeDst,sliceTaken sizeDst,List.drop_zero]
  exact congrArg (EVM.Action.halt 0 false) take

def recordedPair (p : Process) (pool shares : Occurrence) :=
  writeTransient (recorded {p with journal := recorded p pool} shares) p.env.owner 0 0

def issueResult (raw : List Nat) (deps : DSL.Service.Imports) (code : Bytes)
    (issued tokens minted : Nat) (j : State) (p : Process) :=
  Gate.finalResult j p
      (issueFee raw deps code issued)
      (recordedPair p ⟨ServiceCompletion.event raw deps "AddLiquidity",[p.env.sender.val,p.env.value,tokens]⟩
        ⟨transfer,[0,p.env.sender.val,minted]⟩) (.returned (write 32 minted))

theorem Certificate.issue (h : Certificate raw deps code issued removed done reply)
    (img : image p = code) (cpu : p.cpu = ⟨issued,tokens::minted::xs,m⟩)
    (room : xs.length ≤ 1016) (fits : 96 ≤ m.length)
    (rw : p.env.readOnly = false) (j : State) :
    eval j p = issueResult raw deps code issued tokens minted j p := by
  unfold issueResult
  let ev := ServiceCompletion.event raw deps "AddLiquidity"
  let log := block code (issued+3) ev
  have ok := h.actual
  simp only [check,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨_,normalExit⟩,body⟩,_⟩,_⟩ := ok
  change issueBlock code issued done ev = true at body
  simp only [issueBlock,declaration,Region.sees,Bool.and_eq_true,decide_eq_true_eq] at body
  obtain ⟨⟨⟨⟨⟨⟨_,_,arity⟩,dest,value,caller,_⟩,good⟩,dup,zero,store,sender,z,_⟩,emit⟩,⟨push,k⟩,jump,_⟩ := body
  let args := [p.env.sender.val,p.env.value,tokens]
  let q := next p 5 ⟨issued+3,args ++ minted::xs,m⟩ p.journal
  have pre : ReadPath code (snapshot p) ⟨issued,tokens::minted::xs,m⟩ 5
      ⟨issued+3,args ++ minted::xs,m⟩ := by
    walk ReadPath.dest dest (by simp;omega), ReadPath.value value (by simp;omega),
      ReadPath.caller caller (by simp;omega)
    exact ReadPath.refl _
  have entered : Gate.Linear p 5 q := pre p img rfl cpu
  obtain ⟨buf,len,logged⟩ := ServiceEmit.linear (p:=q) (args:=args) (xs:=minted::xs) (m:=m)
    good arity.symm (by simp [args];omega) (space arity fits) rw img rfl
  let t := next q log.fee ⟨log.stop,minted::xs,buf⟩ (recorded q ⟨ev,args⟩)
  let dst := write 32 minted ++ buf.drop 32
  have stored : put buf 0 (write 32 minted) = dst := by
    simpa using putPrefix (x:=minted) (left:=[]) (m:=buf) (off:=0) rfl (by omega)
  have stage : ReadPath code (snapshot t) ⟨log.stop,minted::xs,buf⟩ 12
      ⟨log.stop+5,0::p.env.sender.val::minted::xs,dst⟩ := by
    walk ReadPath.dup1 dup (by simp;omega), ReadPath.zero zero (by simp;omega),
      ReadPath.one (storePaid store (by omega) stored) (by simp;omega),
      ReadPath.caller sender (by simp;omega), ReadPath.zero z (by simp;omega)
    exact ReadPath.refl _
  let u := next t 12 ⟨log.stop+5,0::p.env.sender.val::minted::xs,dst⟩ t.journal
  have unitsLog := unitsPath (p:=u) (a:=0) (b:=p.env.sender.val) (xs:=minted::xs)
    (n:=minted) (tail:=buf.drop 32) emit img rfl (by simp;omega) rw
  let y := next u 1764 ⟨log.stop+5+37,minted::xs,dst⟩
    (recorded u ⟨transfer,[0,p.env.sender.val,minted]⟩)
  have post : ReadPath code (snapshot y) ⟨log.stop+5+37,minted::xs,dst⟩ 11
      ⟨done,minted::xs,dst⟩ := by
    walk ReadPath.push2 _ push k (by simp;omega)
    exact ReadPath.jump jump (doneValid normalExit) (by simp;omega)
  have both := ((entered.trans logged).trans (stage t img rfl rfl)).trans unitsLog
  exact (both.trans (post y img rfl rfl)).finish
    (finish (p:=next y 11 ⟨done,minted::xs,dst⟩ y.journal) (xs:=xs) (m:=dst)
      (v:=minted) normalExit img rfl (by simp [dst]) (by omega) rw j)

theorem Certificate.remove (h : Certificate raw deps code issued removed done reply)
    (img : image p = code) (cpu : p.cpu = ⟨removed,eth::tokens::xs,m⟩)
    (room : xs.length ≤ 1016) (fits : 96 ≤ m.length)
    (rw : p.env.readOnly = false) (j : State) :
    eval j p = Gate.finalResult j p
      (removeFee raw deps code removed)
      (recordedPair p ⟨ServiceCompletion.event raw deps "RemoveLiquidity",[p.env.sender.val,eth,tokens]⟩
        ⟨transfer,[p.env.sender.val,0,read 32 (p.env.data.drop 4)]⟩)
      (.returned (write 32 eth ++ write 32 tokens)) := by
  let ev := ServiceCompletion.event raw deps "RemoveLiquidity"
  let log := block code (removed+4) ev
  have ok := h.actual
  simp only [check,Bool.and_eq_true] at ok
  obtain ⟨⟨_,body⟩,_⟩ := ok
  change removeBlock code removed ev = true at body
  simp only [removeBlock,declaration,Region.sees,Bool.and_eq_true,decide_eq_true_eq] at body
  obtain ⟨⟨⟨⟨⟨⟨_,_,arity⟩,dest,d1,d2,caller,_⟩,good⟩,⟨push,k⟩,load,zero,store,z,sender,_⟩,
    emit⟩,pairExit⟩ := body
  let args := [p.env.sender.val,eth,tokens]
  let q := next p 9 ⟨removed+4,args ++ eth::tokens::xs,m⟩ p.journal
  have pre : ReadPath code (snapshot p) ⟨removed,eth::tokens::xs,m⟩ 9
      ⟨removed+4,args ++ eth::tokens::xs,m⟩ := by
    walk ReadPath.dest dest (by simp;omega), ReadPath.dup2 d1 (by simp;omega),
      ReadPath.dup2 d2 (by simp;omega), ReadPath.caller caller (by simp;omega)
    exact ReadPath.refl _
  have entered : Gate.Linear p 9 q := pre p img rfl cpu
  obtain ⟨buf,len,logged⟩ := ServiceEmit.linear (p:=q) (args:=args) (xs:=eth::tokens::xs) (m:=m)
    good arity.symm (by simp [args];omega) (space arity fits) rw img rfl
  let t := next q log.fee ⟨log.stop,eth::tokens::xs,buf⟩ (recorded q ⟨ev,args⟩)
  let burned := read 32 (p.env.data.drop 4)
  let dst := write 32 burned ++ buf.drop 32
  have stored : put buf 0 (write 32 burned) = dst := by
    simpa using putPrefix (x:=burned) (left:=[]) (m:=buf) (off:=0) rfl (by omega)
  have stage : ReadPath code (snapshot t) ⟨log.stop,eth::tokens::xs,buf⟩ 15
      ⟨log.stop+7,p.env.sender.val::0::eth::tokens::xs,dst⟩ := by
    walk ReadPath.push1 _ push k (by simp;omega), ReadPath.arg load (by simp;omega),
      ReadPath.zero zero (by simp;omega), ReadPath.one (storePaid store (by omega) stored) (by simp;omega),
      ReadPath.zero z (by simp;omega), ReadPath.caller sender (by simp;omega)
    exact ReadPath.refl _
  let u := next t 15 ⟨log.stop+7,p.env.sender.val::0::eth::tokens::xs,dst⟩ t.journal
  have unitsLog := unitsPath (p:=u) (a:=p.env.sender.val) (b:=0) (xs:=eth::tokens::xs)
    (n:=burned) (tail:=buf.drop 32) emit img rfl (by simp;omega) rw
  let y := next u 1764 ⟨log.stop+7+37,eth::tokens::xs,dst⟩
    (recorded u ⟨transfer,[p.env.sender.val,0,burned]⟩)
  have both := ((entered.trans logged).trans (stage t img rfl rfl)).trans unitsLog
  exact both.finish (finishPair (p:=y) (eth:=eth) (tokens:=tokens) (xs:=xs) (m:=dst)
    pairExit img rfl (by simp [dst];omega) (by omega) rw j)

end FormalEVM.IR.Auto.ServiceLiquidityLogs
