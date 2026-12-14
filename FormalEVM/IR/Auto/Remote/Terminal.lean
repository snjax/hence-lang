import FormalEVM.IR.Auto.Remote.Local

namespace FormalEVM.IR.Auto.FrameProof.Remote
open EVM World World.Execution DSL.Fixed
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

variable {σ : Type} {j : State} {f : World.Frame} {Q : Postcondition σ}
  {pc v : Nat} {xs ws : List Nat} {t : Storage.State} {res : Result σ}

private theorem front (v : Nat) (ws : List Nat) :
    EVM.slice (payload (v::ws)) 0 32 = EVM.write 32 v := by
  have head : (EVM.write 32 v ++ payload ws).take 32 = EVM.write 32 v := by
    simpa only [EVM.write_length] using List.take_left (l₁:=EVM.write 32 v) (l₂:=payload ws)
  rw [show payload (v::ws) = EVM.write 32 v ++ payload ws from rfl]
  simp [EVM.slice,head]

theorem Point.replyStep {p : Process}
    (h : Point j f false pc (0::32::xs) (v::ws) t p)
    (op : ((j.ledger.code f.codeAt)[pc]?.getD 0).toNat = 0xf3) :
    EVM.step (image p) (Pure.input p.env) p.cpu = .halt 0 false (EVM.write 32 v) := by
  have price : EVM.expand (payload (v::ws)) 0 32 = 0 := by
    simp [EVM.expand,EVM.memCost,EVM.words]
    omega
  rw [h.code,h.cpu]
  simp only [EVM.step,op,price,front]

theorem At.reply (op : ((j.ledger.code f.codeAt)[pc]?.getD 0).toNat = 0xf3)
    (value : Q res t (EVM.write 32 v)) :
    At j f false Q pc (0::32::xs) (v::ws) t (.done res) := by
  intro p h _
  rw [halt (halt_pure (h.replyStep op) (Nat.zero_le _))]
  exact .returned h.depth h.ledger value

private theorem clear {k : State}
    (same : k.ledger = (patch (base j f true) f.owner t).ledger)
    (free : j.ledger.state.transient f.owner 0 = 0) :
    (writeTransient k f.owner 0 0).ledger = (patch j f.owner t).ledger := by
  have replace {a b : State} (h : a.ledger = b.ledger) :
      (writeTransient a f.owner 0 0).ledger = (writeTransient b f.owner 0 0).ledger := by
    simp only [writeTransient,h]
  rw [replace same]
  change (patch (writeTransient (writeTransient j f.owner 0 1) f.owner 0 0) f.owner t).ledger = _
  rw [Gate.restored free]

theorem Point.stopStep {p : Process} (h : Point j f true pc xs ws t p)
    (op : ((j.ledger.code f.codeAt)[pc+3]?.getD 0).toNat = 0) :
    EVM.step (image (Gate.release p)) (Pure.input (Gate.release p).env)
        (Gate.release p).cpu = .halt 0 false [] := by
  change EVM.step (image p) (Pure.input p.env) {p.cpu with pc:=p.cpu.pc+3} = _
  rw [h.code,h.cpu]
  simp only [EVM.step,op]

theorem Through.done {transport : Transport} (ready : Ready j f true)
    (release : Gate.Release (j.ledger.code f.codeAt) pc)
    (op : ((j.ledger.code f.codeAt)[pc+3]?.getD 0).toNat = 0)
    (width : xs.length ≤ 1022) (finish : ∀ obs post gas, post.depth = j.depth →
       post.ledger = (patch j f.owner t).ledger →
       transport.post obs (some ⟨post,.returned [],gas,obs⟩)) :
    Through j f true transport pc xs ws t := by
  intro p h _
  change transport.post p.observations (eval transport.entry p)
  have ok : Gate.Release (image p) p.cpu.pc := by rw [h.code,h.cpu];exact release
  have path := ok.path_rw (p:=p) (by rw [h.cpu];exact width) (by rw [h.env];exact ready.writable rfl)
  by_cases paid : 104 ≤ p.env.gas
  · rw [path.paid paid]
    rw [halt (halt_pure (h.stopStep op) (Nat.zero_le _))]
    have ledger := clear h.ledger ready.free
    rw (occs := .pos [1]) [←h.owner] at ledger
    exact finish _ _ _ h.depth ledger
  · rw [path.low (Nat.lt_of_not_le paid)]
    exact transport.low _

theorem At.done (ready : Ready j f true)
    (release : Gate.Release (j.ledger.code f.codeAt) pc)
    (op : ((j.ledger.code f.codeAt)[pc+3]?.getD 0).toNat = 0)
    (width : xs.length ≤ 1022) (value : Q res t []) :
    At j f true Q pc xs ws t (.done res) := by
  let k : Transport := ⟨j, fun obs out => Handles j f true Q obs (.done res) out,fun _ => .exhausted⟩
  exact Through.done (transport:=k) ready release op width (fun _ _ _ hd eq => .returned hd eq value)

end FormalEVM.IR.Auto.FrameProof.Remote
