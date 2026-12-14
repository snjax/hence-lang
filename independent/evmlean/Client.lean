import ClientPrefix
import ClientSuffix

namespace FormalEVM.Bridge.Pure.Client
open Ethereum (State UInt256)
open FormalEVM.EVM FormalEVM.Proof LibraryClient
open FormalEVM.World (Address)
set_option maxHeartbeats 1000000
set_option maxRecDepth 9000

variable {lib : DSL.Contract} {init rt : Bytes} {base total : Nat} {early unknown : Input → Nat}
    {rs : List LibraryABI.Row} {r : LibraryABI.Row}
    {a : Address} {s t u : State} {fuel : Nat} {j : World.Execution.State} {f : World.Frame}

private theorem truncate (row : LibraryABI.Entry lib rs r) (i : EVM.Input) (hit : accepts r.id i) :
    LibraryABI.invoice rs early unknown (LibraryCall.args i.data) = LibraryABI.charge r i := by
  have cut : (LibraryCall.args i.data).data = i.data.take 68 := by
    unfold LibraryCall.args
    rw [EVM.sliceTaken (show 0 + 68 ≤ i.data.length from hit.1.2),List.drop_zero]
  have valid : LibraryABI.allowed (LibraryCall.args i.data) :=
    ⟨rfl,by rw [LibraryCall.args_length]⟩
  rw [LibraryABI.invoice,ite_eq_left valid,cut,readTake (by decide : 4 ≤ 68),hit.2,row.identified]
  change LibraryABI.charge r (LibraryCall.args i.data) = _
  unfold LibraryABI.charge output x y
  rw [cut,List.drop_take,List.drop_take,readTake (by decide : 32 ≤ 68-4),
    readTake (by decide : 32 ≤ 68-36)]

private theorem width (p : World.Execution.Process) (a : Address) (data : Bytes) (i : EVM.Input) :
    let res := LibraryCall.reply p a data (LibraryABI.charge r i)
    res.success = true → res.output.length = 32 := by
  unfold LibraryABI.charge
  cases output r.method i <;> dsimp only [LibraryCall.reply] <;> split <;> simp
  all_goals split <;> simp


private theorem positive (p : World.Execution.Process) (a : Address) (raw : Bytes) (b : Bill) :
    0 < (LibraryCall.reply p a raw b).paid := by
  have h : 0 < LibraryCall.fee p a := by unfold LibraryCall.fee; split <;> decide
  unfold LibraryCall.reply
  split
  · exact h
  split <;> exact Nat.lt_of_lt_of_le h (Nat.le_add_right _ _)

theorem finishCall (h : Context s j f r.id a)
    (same : Untouched s t)
    (after : Static.Resumed t u a
      (LibraryCall.next (prepared j f a) a f.data (LibraryABI.charge r (World.Pure.input f))))
    (budget : gas u < fuel) :
    let p := prepared j f a
    let res := LibraryCall.reply p a f.data (LibraryABI.charge r (World.Pure.input f))
    Reported s j a (finish j (j.touch a) (p.env.gas-res.paid) res.success res.output res.observed)
      (reference u fuel) := by
  intro p res
  have env := after.env.trans same.env
  have pc : (frame u).pc = 55 := after.pc
  have st : (frame u).stack = [if res.success then 1 else 0] := after.stack
  have mem : (frame u).memory ++ List.replicate 28 0 =
      put (LibraryCall.buffer f.data) 0 (res.output.take 32) := after.memory
  have ready : Ready (runtime r.id a) (World.Pure.input f)
      ⟨55,[if res.success then 1 else 0],(frame u).memory⟩ u := by
    refine ⟨?_,?_,?_,?_,h.ready.size,h.ready.bound⟩
    · unfold image; rw [env]; exact h.entry.installed
    · unfold input; rw [env]; exact h.args
    · rw [←pc,←st]
    · change u.machineState.activeWords.toNat = words (frame u).memory.length
      rw [after.active,paddedMemory _ _ mem]; rfl
  rw [← show gas u = p.env.gas - res.paid from after.gasEq]
  exact finished ready budget res.observed (after.accounts.trans same.accounts) env
    (by rw [after.substate,same.substate])
    (fun ok => returned _ _ mem (width p a f.data (World.Pure.input f) ok))

theorem clientReport (row : LibraryABI.Entry lib rs r)
    (runLib : Implements rt (LibraryABI.invoice rs early unknown))
    (h : Context s j f r.id a) (installed : Installed s.accountMap a rt)
    (enough : gas s < fuel) :
    Reported s j a (report r a j f) (reference s fuel) := by
  have bound : r.id < 2^32 := row.selectorID ▸ EVM.methodID_lt _
  unfold report
  split
  next hit =>
    have start := beforeCall h enough bound hit
    let p := prepared j f a
    dsimp only
    by_cases low : f.gas < 89
    · rw [ite_eq_left low] at start
      rw [ite_eq_left (Or.inl low)]
      exact ⟨start,rfl,rfl⟩
    rw [ite_eq_right low] at start
    obtain ⟨t,(_|n),align,same,room,path⟩ := start
    · omega
    have inst : Installed t.accountMap a rt := by rw [same.accounts]; exact installed
    have code : image t = runtime r.id a := by unfold image; rw [same.env]; exact h.entry.installed
    have op : (image t)[p.cpu.pc]? = some 0xfa := by rw [code]; rfl
    obtain ⟨u,step,after⟩ := Static.invoke runLib inst align
      (show p.cpu.memory = LibraryCall.mem f.data from rfl) op
      (by rw [code,length]; decide) rfl (Static.invoiceWidth _ _ _)
    rw [path]
    split
    next short =>
      rw [ite_eq_left (short.resolve_left low)] at step
      exact ⟨fail step,rfl,rfl⟩
    next high =>
      rw [ite_eq_right (fun low => high (.inr low))] at step
      rw [resume step after.env]
      have bill := truncate (early:=early) (unknown:=unknown) row (World.Pure.input f) hit
      change LibraryABI.invoice rs early unknown (LibraryCall.args f.data) = _ at bill
      rw [bill] at after
      apply finishCall h same after
      let b := LibraryABI.charge r (World.Pure.input f)
      have left : gas u = p.env.gas - (LibraryCall.reply p a f.data b).paid := after.gasEq
      have fee : LibraryCall.fee p a ≤ p.env.gas := Nat.le_of_not_lt (fun l => high (.inr l))
      have paid := positive p a f.data b
      have min : 0 < LibraryCall.fee p a := by unfold LibraryCall.fee; split <;> decide
      rw [align.gasEq] at room
      change p.env.gas < n+1 at room
      omega
  next miss =>
    have start := gate (a:=a) (World.Pure.input f) bound
    rw [ite_eq_right miss] at start
    rw [←h.budget]
    exact refused (start.trans deny) h.ready enough s []

/-- Full short client, not just a theorem about an already entered
    STATICCALL. Every method may be chosen as the single exported row. -/
def Certified (_ : LibraryABI.Certified lib init rt base total early unknown rs) : Prop :=
  ∀ (r : LibraryABI.Row), r ∈ rs → ∀ (a : Address) (s : State) (j : World.Execution.State)
    (f : World.Frame), Context s j f r.id a →
    World.Calls.precompile f.codeAt = false → j.ledger.code f.codeAt = runtime r.id a →
    World.Calls.precompile a = false → j.ledger.code a = rt →
    (∃ acc, s.accountMap.get? a = some acc ∧ acc.code.data.toList = rt) →
    World.Execution.run j f = some (report r a j f) ∧
      ∀ fuel, gas s < fuel → Reported s j a (report r a j f) (reference s fuel)

theorem certified (cert : LibraryABI.Certified lib init rt base total early unknown rs)
    (runLib : Implements rt (LibraryABI.invoice rs early unknown)) : Certified cert := by
  intro r member a s j f h ordinary loaded native installed acc
  exact ⟨execute cert member ordinary loaded native installed,
    fun _ enough => clientReport (cert.checked r member) runLib h
      ⟨Static.ordinary native,acc⟩ enough⟩

end FormalEVM.Bridge.Pure.Client
