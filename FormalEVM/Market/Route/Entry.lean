import FormalEVM.Market.Route.Front

namespace FormalEVM.Market.Route
open World World.Execution
open DSL.Exchange.Full.Route (Order)
set_option maxHeartbeats 800000
set_option maxRecDepth 20000

def Kind.setup (k : Kind) : Nat :=
  if k.market = .token then 17 else 11

def Kind.body (k : Kind) (d : Snapshot) : EVM.Frame :=
  let place := fun asset recipient =>
    if k.market = .token then EVM.Frame.mk 1445 [asset,start k.exact,recipient] []
    else ⟨start k.exact,[asset,recipient],[]⟩
  if k.transfer then place (Peer.word d.input 164) (Peer.word d.input 132)
  else place (Peer.word d.input 132) d.caller

def Kind.cost (k : Kind) := k.fee + 105 + k.setup

def Kind.enter (k : Kind) (p : Process) :=
  next p k.cost (k.body (snapshot p)) (writeTransient p.journal p.env.owner 0 1)

variable (k : Kind) (d : Snapshot)

theorem Kind.acquire : Gate.Acquire code k.lock := by
  obtain ⟨m,w,t⟩ := k
  cases w <;> cases t <;> cases m <;> exact ⟨rfl,rfl,rfl,rfl⟩

private theorem jump : ReadPath code d {(k.hit d) with pc := k.lock+4} k.setup (k.body d) := by
  refine plain fun e s _ => ?_
  obtain ⟨m,w,t⟩ := k
  cases w <;> cases t <;> cases m
  · exact Paths.jumpTSI _ _ _ _ _
  · exact Paths.jumpESI _ _ _ _ _
  · exact Paths.jumpTTI _ _ _ _ _
  · exact Paths.jumpETI _ _ _ _ _
  · exact Paths.jumpTSO _ _ _ _ _
  · exact Paths.jumpESO _ _ _ _ _
  · exact Paths.jumpTTO _ _ _ _ _
  · exact Paths.jumpETO _ _ _ _ _

variable {k : Kind} {p : Process} {sig : Nat}

theorem entry (img : image p = code) (cpu : p.cpu = ⟨k.pc,[sig],[]⟩)
    (ok : k.Ready (snapshot p)) (rw : p.env.readOnly = false) :
    Gate.Linear p k.cost (k.enter p) := by
  cases front k (snapshot p) sig with
  | denied off => exact (off ok).elim
  | passed _ verified =>
    let q := next p k.fee (k.hit (snapshot p)) p.journal
    have path : Gate.Linear p k.fee q := verified p img rfl cpu
    have lock : Gate.Acquire (image q) q.cpu.pc := by
      rw [show image q = code from img]
      exact k.acquire
    have marked := lock.path_rw (k.hit_room (snapshot p)) rw
    have body := jump k (snapshot p) (Gate.acquire q) img rfl rfl
    simpa only [q,Kind.cost,Kind.enter,Gate.acquire,Gate.write,next,Nat.sub_sub]
      using (path.trans marked).trans body

theorem inactive_eq (img : image p = code) (cpu : p.cpu = ⟨k.pc,[sig],[]⟩)
    (off : ¬ k.Ready (snapshot p)) (j : State) :
    k.frontFee (snapshot p) ≤ k.fee ∧ eval j p = Gate.rejected j p (k.frontFee (snapshot p)+5) := by
  cases front k (snapshot p) sig with
  | passed ok => exact (off ok).elim
  | @denied _ gas xs paid cheap room path =>
    rw [←paid]
    let q := next p gas ⟨63,xs,[]⟩ p.journal
    have deny : Gate.Deny (image q) 63 := by rw [show image q = code from img]; exact Guards.deny
    exact ⟨cheap,
      deny.linear (path p img rfl cpu) (s:=xs) (m:=[]) rfl (by omega) j⟩

theorem inactive (img : image p = code) (cpu : p.cpu = ⟨k.pc,[sig],[]⟩)
    (off : ¬ k.Ready (snapshot p)) (j : State) :
    ∃ gas, gas ≤ k.fee+5 ∧ eval j p = Gate.rejected j p gas := by
  obtain ⟨cost,eq⟩ := inactive_eq img cpu off j
  exact ⟨_,Nat.add_le_add_right cost 5,eq⟩

theorem readOnly (img : image p = code) (cpu : p.cpu = ⟨k.pc,[sig],[]⟩)
    (ok : k.Ready (snapshot p)) (ro : p.env.readOnly = true) (j : State) :
    eval j p = some ⟨j,.exception,0,p.observations⟩ := by
  cases front k (snapshot p) sig with
  | denied off => exact (off ok).elim
  | passed _ verified =>
    let q := next p k.fee (k.hit (snapshot p)) p.journal
    have path : Gate.Linear p k.fee q := verified p img rfl cpu
    by_cases low : p.env.gas < k.fee
    · exact path.low low j
    rw [path.paid (Nat.le_of_not_lt low) j]
    have lock : Gate.Acquire (image q) q.cpu.pc := by
      rw [show image q = code from img]
      exact k.acquire
    exact lock.static (k.hit_room (snapshot p)) ro j

end FormalEVM.Market.Route
