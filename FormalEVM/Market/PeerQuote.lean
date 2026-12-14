import FormalEVM.Market.PeerAssembly

/-! Checked static quotation by an untrusted ETH-to-token peer. -/
namespace FormalEVM.Market.Peer.Quote
open World World.Execution
set_option maxRecDepth 65000
set_option maxHeartbeats 3000000

def cost (m : Bytes) := headFee 0x59e94862 m + 13

private theorem head : Head code 3053 0x59e94862 4 :=
  ⟨rfl,by decide +kernel,rfl,rfl,rfl,rfl,rfl,⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩

variable {peer : Address} {xs : List Nat} {p : Process}

private theorem sizes (i : EVM.Input) (m : Bytes) (width : (peer.val::xs).length ≤ 1018) :
    EVM.Path code i ⟨3069,peer.val::xs,m⟩ 13
      ⟨3076,peer.val::0::36::0::32::peer.val::xs,m⟩ := by
  let s := peer.val::xs
  refine EVM.Path.first (g:=3) (b:=⟨3071,32::s,m⟩) rfl (by simp [s] at *;omega) ?_
  refine EVM.Path.first (g:=2) (b:=⟨3072,0::32::s,m⟩) rfl (by simp [s] at *;omega) ?_
  refine EVM.Path.first (g:=3) (b:=⟨3074,36::0::32::s,m⟩) rfl (by simp [s] at *;omega) ?_
  refine EVM.Path.first (g:=2) (b:=⟨3075,0::36::0::32::s,m⟩) rfl (by simp [s] at *;omega) ?_
  exact EVM.Path.first (g:=3) (b:=⟨3076,peer.val::0::36::0::32::s,m⟩) rfl
    (by simp [s] at *;omega) (.refl _)

theorem path (i : EVM.Input) (m : Bytes) (width : (peer.val::xs).length ≤ 1018) :
    EVM.Path code i ⟨3053,peer.val::xs,m⟩ (cost m)
      ⟨3076,peer.val::0::36::0::32::peer.val::xs,quoteData i ++ m.drop 36⟩ :=
  (head.run i m (by omega)).trans (sizes _ _ width)

def ready (p : Process) (peer : Address) (xs : List Nat) :=
  next p (cost p.cpu.memory)
    ⟨3076,peer.val::0::36::0::32::peer.val::xs,quoteData (Pure.input p.env) ++ p.cpu.memory.drop 36⟩
    p.journal

theorem prepare (img : image p = code) (pc : p.cpu.pc = 3053)
    (stack : p.cpu.stack = peer.val::xs) (width : (peer.val::xs).length ≤ 1018) :
    Gate.Linear p (cost p.cpu.memory) (ready p peer xs) := by
  apply Gate.Linear.pure
  have cpu : p.cpu = ⟨3053,peer.val::xs,p.cpu.memory⟩ := by rw [←pc,←stack]
  rw [img,cpu]
  exact path _ _ width

theorem site (img : image p = code) (width : (peer.val::xs).length ≤ 1018) :
    StaticRead.Site (ready p peer xs) peer (quoteData (Pure.input p.env)) (peer.val::xs) := by
  have same : image (ready p peer xs) = code := img
  have pos : (ready p peer xs).cpu.pc = 3076 := rfl
  refine ⟨?_,?_,?_,?_,?_,width⟩
  · rw [opcode,same,pos]; rfl
  · rw [same,pos]; rfl
  · simp only [ready,next,quoteLength]
  · exact List.take_left
  · simp only [ready,next,List.length_append,quoteLength]; omega

def invoke (j : State) (q : Process) (peer : Address) (args : Bytes)
    (s : List Nat) : Option Outcome :=
  if q.env.gas < StaticRead.fee q peer then some ⟨j,.exception,0,q.observations⟩
  else if q.journal.depth+1 > 1024 then
    PeerCall.settle j (StaticRead.declined q peer s) s .refused
  else (run (StaticRead.entry q peer) (StaticRead.child q peer args)).bind
    (fun a => PeerCall.settle j (StaticRead.finish q peer args s a) s a.exit)

theorem checked (img : image p = code) (pc : p.cpu.pc = 3053)
    (stack : p.cpu.stack = peer.val::xs) (width : (peer.val::xs).length ≤ 1018) (j : State) :
    eval j p =
      if p.env.gas < cost p.cpu.memory then some ⟨j,.exception,0,p.observations⟩
      else invoke j (ready p peer xs) peer (quoteData (Pure.input p.env)) (peer.val::xs) := by
  have tr := prepare img pc stack width
  split
  · exact tr.low (by assumption) j
  next paid =>
    let q := ready p peer xs
    have same : image q = code := img
    have test : PeerCall.Guard (image q) q.cpu.pc 63 := by rw [same]; exact Guards.peerQuote
    rw [tr.paid (Nat.le_of_not_lt paid) j]
    exact (site img width).checkedWord test j

end FormalEVM.Market.Peer.Quote
