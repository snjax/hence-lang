import FormalEVM.Market.Direct.Guard

namespace FormalEVM.Market.Direct
open EVM World.Execution
set_option maxRecDepth 16000
set_option maxHeartbeats 600000

def guardStart (d : Snapshot) (k : Arm) (p : Process) :=
  next p (checkFee k) ⟨k.acquire,k.stack d,[]⟩ p.journal

def requesting (d : Snapshot) (k : Arm) (p : Process) :=
  atQuery d k (guardStart d k p)

variable {p : Process} {d : Snapshot} {k : Arm} {sig : Nat}

theorem passed (img : image p = code) (snap : snapshot p = d)
    (cpu : p.cpu = ⟨k.pc,[sig],[]⟩) (ok : k.accepted d = true) :
    Gate.Linear p (checkFee k) (guardStart d k p) := by
  have h := inspected k d sig
  rw [ok] at h
  exact (show ReadPath code d _ _ _ from h) p img snap cpu

theorem static (img : image p = code) (snap : snapshot p = d)
    (cpu : p.cpu = ⟨k.pc,[sig],[]⟩) (ok : k.accepted d = true)
    (ro : p.env.readOnly = true) (j : State) :
    eval j p = some ⟨j,.exception,0,p.observations⟩ := by
  have h := passed img snap cpu ok
  by_cases low : p.env.gas < checkFee k
  · exact h.low low j
  rw [h.paid (Nat.le_of_not_lt low)]
  obtain ⟨site,width⟩ := lockReady (p:=guardStart d k p) (d:=d) (k:=k) img rfl
  exact site.static width ro j

theorem started (img : image p = code) (snap : snapshot p = d)
    (cpu : p.cpu = ⟨k.pc,[sig],[]⟩) (ok : k.accepted d = true)
    (rw : p.env.readOnly = false) :
    Gate.Linear p (checkFee k + 122) (requesting d k p) :=
  (passed img snap cpu ok).trans (lock (p:=guardStart d k p) (d:=d) (k:=k) img rfl snap rw)

theorem launched (img : image p = code) (snap : snapshot p = d)
    (cpu : p.cpu = ⟨k.pc,[sig],[]⟩) (ok : k.accepted d = true)
    (rw : p.env.readOnly = false) {token : World.Address}
    (slot : (project p.journal p.env.owner).current 0 = token.val) (j : State) :
    let q := requesting d k p
    eval j p =
      if p.env.gas < checkFee k + 122 ∨ q.env.gas < Query.fee q then
        some ⟨j,.exception,0,p.observations⟩
      else Query.invoke j q token (k.top d) k.reserve (k.rest d) := by
  have path := started img snap cpu ok rw
  dsimp only
  by_cases low : p.env.gas < checkFee k + 122
  · rw [ite_eq_left (.inl low),path.low low]
  rw [path.paid (Nat.le_of_not_lt low)]
  simp only [or_iff_right low]
  exact queryCall (p:=guardStart d k p) img slot d k j

end FormalEVM.Market.Direct
