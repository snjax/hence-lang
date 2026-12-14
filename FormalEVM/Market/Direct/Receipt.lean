import FormalEVM.Market.Purchase

namespace FormalEVM.Market.Direct
open World World.Execution
set_option maxRecDepth 24000
set_option maxHeartbeats 1300000

def tokenPurchase (owner caller eth bought : Nat) : EVM.Storage.Log :=
  ⟨owner,[0xcd60aa75dea3072fbc07ae6d7d856b5dc5f4eee88854f5b4abf7b680ef8bc50f,
    caller,eth,bought],[]⟩

def recorded (p : Process) (eth bought : Nat) :=
  let j := p.journal
  let l := j.ledger.state
  let event := tokenPurchase p.env.owner p.env.sender eth bought
  {j with ledger := {j.ledger with state := {l with logs := l.logs ++ [event]}}}

def paid (p : Process) (eth bought : Nat) :=
  writeTransient (recorded p eth bought) p.env.owner 0 0

private theorem paidLog (i : EVM.Input) (e : EVM.Storage.Env) (s : EVM.Storage.State)
    (b a v to : Nat) (m : EVM.Bytes) (rw : e.static = false) :
    EVM.Storage.Plain code i e ⟨2368,[b,a,v,to],m⟩ s 1903
      ⟨if i.data.length = 0 then 2412 else 1493,[v,to],m⟩
      {s with logs := s.logs ++ [tokenPurchase e.self e.caller a b]} := by
  let tag := EVM.read 32 (code.drop 2372)
  refine EVM.Storage.first (g:=1) (b:=⟨2369,[b,a,v,to],m⟩) (t:=s) rfl (by simp) ?_
  refine EVM.Storage.first (g:=3) (b:=⟨2370,[a,b,v,to],m⟩) (t:=s) rfl (by simp) ?_
  refine EVM.Storage.first (g:=2) (b:=⟨2371,[e.caller,a,b,v,to],m⟩) (t:=s) rfl (by simp) ?_
  refine EVM.Storage.first (g:=3) (b:=⟨2404,[tag,e.caller,a,b,v,to],m⟩) (t:=s) rfl (by simp) ?_
  refine EVM.Storage.first (g:=2) (b:=⟨2405,[0,tag,e.caller,a,b,v,to],m⟩) (t:=s) rfl (by simp) ?_
  refine EVM.Storage.first (g:=2) (b:=⟨2406,[0,0,tag,e.caller,a,b,v,to],m⟩) (t:=s) rfl (by simp) ?_
  let t := {s with logs := s.logs ++ [tokenPurchase e.self e.caller a b]}
  refine EVM.Storage.first (g:=1875) (b:=⟨2407,[v,to],m⟩) (t:=t) ?_ (by simp) ?_
  · change EVM.Storage.extra 0xa4 e ⟨2406,[0,0,tag,e.caller,a,b,v,to],m⟩ s = _
    simp only [EVM.Storage.extra,rw,Bool.false_or]
    rfl
  refine EVM.Storage.first (g:=2) (b:=⟨2408,[i.data.length,v,to],m⟩) (t:=t) rfl (by simp) ?_
  refine EVM.Storage.first (g:=3) (b:=⟨2411,[1493,i.data.length,v,to],m⟩) (t:=t) rfl (by simp) ?_
  refine EVM.Storage.first (g:=10) (b:=⟨if i.data.length = 0 then 2412 else 1493,[v,to],m⟩)
    (t:=t) (EVM.Storage.branchWord rfl doneValid) (by simp) ?_
  exact .refl _ _

private theorem silent {p : Process} {v to : Nat} {m : Bytes}
    (img : image p = code) (cpu : p.cpu = ⟨2412,[v,to],m⟩)
    (rw : p.env.readOnly = false) (j : State) :
    eval j p = Gate.finalResult j p 104 (writeTransient p.journal p.env.owner 0 0)
      (.returned []) := by
  have unlock : Gate.Release (image p) p.cpu.pc := by
    rw [img,cpu]
    exact ⟨rfl,rfl,rfl⟩
  have clear := unlock.path_rw (by rw [cpu]; simp) rw
  apply clear.returned
  change EVM.step (image p) _ {p.cpu with pc := p.cpu.pc+3} = _
  rw [img,cpu]
  rfl

/-- Successful token purchase. A receive on empty calldata emits the
    same event as a swap, unlocks and stops without returning a word. -/
theorem tokenPaid {p : Process} {a b v to : Nat} {m : Bytes}
    (img : image p = code) (cpu : p.cpu = ⟨2368,[b,a,v,to],m⟩)
    (allocated : 32 ≤ m.length) (rw : p.env.readOnly = false) (j : State) :
    eval j p = Gate.finalResult j p (if p.env.data.length = 0 then 2007 else 2030) (paid p a b)
      (.returned (if p.env.data.length = 0 then [] else EVM.write 32 v)) := by
  let q := next p 1903 ⟨if p.env.data.length = 0 then 2412 else 1493,[v,to],m⟩ (recorded p a b)
  have path : Gate.Linear p 1903 q := by
    have h := paidLog (Pure.input p.env) (context p.journal p.env)
      (project p.journal p.env.owner) b a v to m rw
    rw [← img,← cpu] at h
    unfold q
    rw [← patch_project (recorded p a b) p.env.owner]
    exact Gate.Linear.storage h
  by_cases empty : p.env.data.length = 0
  · simp only [empty,ite_true]
    exact path.finish (silent (p:=q) (v:=v) (to:=to) (m:=m) img
      (by simp [q,next,empty]) rw j)
  · simp only [empty,ite_false]
    exact path.finish (done (p:=q) (v:=v) (xs:=[to]) (m:=m) img
      (by simp [q,next,empty]) allocated (by simp) rw j)

end FormalEVM.Market.Direct
