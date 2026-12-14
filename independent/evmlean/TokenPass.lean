import TokenAfter

/-! A checked ERC-20 reply satisfies all three V1 conditions exactly for
    a successful, sufficiently funded transfer at a permitted depth. -/
namespace FormalEVM.Bridge.ERC20.Pool
open Ethereum (State UInt256 AccountAddress)
open FormalEVM.EVM
open FormalEVM.V1 (Packet)
open FormalEVM.Token
open Slots.Message
open Slots.Token.Runtime (rt)
open Pure.Static (price)
set_option maxHeartbeats 300000
set_option maxRecDepth 8000

variable {s : State} {p : Packet} {coin other : AccountAddress} {tail : List UInt256}

def Pass (p : Packet) (coin : AccountAddress) (tail : List UInt256) (s : State) : Prop :=
  let t := after p coin tail s
  Accept (flagOf (raw p coin tail s)) (UInt256.ofNat t.machineState.returnData.size).toNat
    t.machineState.memory.data.toList

private theorem pass (r : Reply) (hr : raw p coin tail s = r) :
    Pass p coin tail s ↔
      Accept (flagOf r) (UInt256.ofNat r.2.2.2.2.size).toNat
        (r.2.2.2.2.write 0 s.machineState.memory 0 (count r.2.2.2.2)).data.toList := by
  subst r
  rfl

theorem fail {r : Reply} (hr : raw p coin tail s = r) (bad : r.2.2.2.1 = false) :
    ¬Pass p coin tail s := by
  rw [pass r hr,Accept,flagOf,bad]
  exact fun h => h.1 rfl

theorem tooDeep (depth : ¬s.executionEnv.depth < 1024) : ¬ Pass p coin tail s := by
  refine fail rfl ?_
  rw [raw,Site.reply,ite_eq_right (show ¬(atCall s).executionEnv.depth < 1024 from depth)]

private theorem sent (depth : s.executionEnv.depth < 1024) :
    raw p coin tail s = (child p coin tail s).send := by
  rw [raw,Site.reply,ite_eq_left (show (atCall s).executionEnv.depth < 1024 from depth)]
  rfl

private theorem first (n x : Nat) (rest : Bytes) :
    EVM.read n (write n x ++ rest) = EVM.read n (write n x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [write,List.cons_append,EVM.read,List.headD_cons,List.tail_cons,ih]

theorem Ready.accepts (h : Ready s p coin other tail)
    {r : Reply} (hr : raw p coin tail s = r) (ok : r.2.2.2.1 = true)
    (data : r.2.2.2.2 = Pure.packed (write 32 1)) :
    Pass p coin tail s ∧
    (after p coin tail s).machineState.memory.data.toList = write 32 1 ++ p.tail := by
  let d := Pure.packed (write 32 1)
  have old : s.machineState.memory.data.toList.length = 128 := by rw [h.memory,p.memory_length]
  have n : d.size = 32 := by rw [←ByteArray.length_toList,Pure.packed_list,write_length]
  have left : (d.write 0 s.machineState.memory 0 (count d)).data.toList = write 32 1 ++ p.tail := by
    rw [copied _ _ old,h.memory,show count d = 32 by rw [count,n];decide,
      Pure.packed_list,List.take_of_length_le (by simp)]
    congr 1
  constructor
  · rw [pass r hr,flagOf,ok,data,Accept,left]
    refine ⟨by decide,?_,?_⟩
    · change 32 ≤ (UInt256.ofNat d.size).toNat
      rw [n]
      decide
    · rw [first,read_write]
  · let b := (raw p coin tail s).2.2.2.2
    change (b.write 0 s.machineState.memory 0 (count b)).data.toList = _
    unfold b
    rw [hr,data]
    exact left

theorem Ready.passes (h : Ready s p coin other tail)
    (keys : Scope) (z next : DSL.State) (trace : List DSL.Effect)
    (valid : DSL.Examples.Token.Reachable z)
    (state : Resident keys ((child p coin tail s).start rt) z)
    (layout : Covers keys p.input (Slots.env ((child p coin tail s).start rt)) p.method)
    (allowed : Admitted p s z ⟨.success 1,trace⟩ next) :
    let q := child p coin tail s
    ∃ cost need : Nat, cost ≤ need ∧
      (Pass p coin tail s ↔ s.executionEnv.depth < 1024 ∧ need ≤ q.gas.toNat) ∧
      (Pass p coin tail s →
        (after p coin tail s).machineState.memory.data.toList = write 32 1 ++ p.tail ∧
        gas (after p coin tail s) = gas s - (2 + price s coin + cost) ∧
        ∃ t : State, (after p coin tail s).accountMap = t.accountMap ∧
          (after p coin tail s).substate = t.substate ∧
          Resident keys t next ∧ Trace (Slots.env (q.start rt)) (Slots.project (q.start rt)) trace
            (journal t) ∧
          ∀ k : UInt256, ¬ Writable (Pure.input (q.start rt)) (Slots.env (q.start rt)) k.toNat →
            storage t k = storage (q.start rt) k) := by
  obtain ⟨cost,need,le,run⟩ := h.moves keys z next trace valid state layout allowed
  refine ⟨cost,need,le,?_⟩
  by_cases depth : s.executionEnv.depth < 1024
  · split at run
    next low =>
      have no := fail ((sent depth).trans run) rfl
      exact ⟨iff_of_false no (fun x => Nat.not_le_of_lt low x.2),fun v => False.elim (no v)⟩
    next funded =>
      obtain ⟨t,report,paid,_,rep,logs,keeps⟩ := run
      have hr := (sent depth).trans report
      obtain ⟨ok,memory⟩ := h.accepts hr rfl rfl
      refine ⟨iff_of_true ok ⟨depth,Nat.le_of_not_lt funded⟩,fun _ =>
        ⟨memory,?_,t,?_,?_,rep,logs,keeps⟩⟩
      · let c := site p coin tail
        change ((s.machineState.gasAvailable.subNat 2).subNat
          (Pure.Static.grant (atCall s) c.target + price (atCall s) c.target -
            (raw p coin tail s).2.1.toNat)).toNat = _
        rw [hr,Ethereum.Sat256.subNat_toNat,Ethereum.Sat256.subNat_toNat]
        have fees : price (atCall s) c.target = price s coin := by unfold c; rw [target]; rfl
        have quota : (child p coin tail s).gas.toNat = Pure.Static.grant (atCall s) c.target := by
          unfold c; rw [target]; exact h.env.2.2.2
        rw [fees,←quota]
        change s.machineState.gasAvailable.toNat - 2 - (_ + _ - gas t) = _
        rw [paid]
        unfold gas
        omega
      · exact congrArg Prod.fst hr
      · exact congrArg (fun r => r.2.2.1) hr
  · exact ⟨iff_of_false (tooDeep depth) (fun x => depth x.1), fun v => False.elim (tooDeep depth v)⟩

theorem Ready.fails (h : Ready s p coin other tail)
    (keys : Scope) (z : DSL.State) (reason : DSL.Failure) (valid : DSL.Examples.Token.Reachable z)
    (state : Resident keys ((child p coin tail s).start rt) z)
    (layout : Covers keys p.input (Slots.env ((child p coin tail s).start rt)) p.method)
    (denied : Admitted p s z ⟨.failure reason,[]⟩ z) :
    ¬ Pass p coin tail s := by
  by_cases depth : s.executionEnv.depth < 1024
  · rcases h.refused keys z reason valid state layout denied with ⟨_,_,bad⟩|⟨_,_,_,_,_,run⟩
    · exact fail ((sent depth).trans bad) rfl
    · split at run
      · exact fail ((sent depth).trans run) rfl
      · obtain ⟨_,_,bad⟩ := run
        exact fail ((sent depth).trans bad) rfl
  · exact tooDeep depth

/-- Any failed validation terminates this frame. A failure while paying
    for GAS, CALL or the checks also cannot publish an intermediate state. -/
theorem Ready.rejected (h : Ready s p coin other tail)
    (small : (Pure.input s).data.length < modulus) (fuel : Nat) (budget : gas s < fuel)
    (bad : ¬Pass p coin tail s) :
    if gas s < 2 + price s coin ∨ gas (after p coin tail s) < 46 then
      reference s fuel = .error .OutOfGass
    else ∃ g : UInt256, reference s fuel = .ok (.revert g .empty) ∧
      g.toNat = gas (after p coin tail s) - 46 := by
  have exec := h.validate small fuel budget
  by_cases low : gas s < 2 + price s coin
  · rw [ite_eq_left (Or.inl low)]
    rwa [ite_eq_left low] at exec
  rw [ite_eq_right low] at exec
  simp only [low,false_or]
  unfold Gate at exec
  dsimp only at exec
  split at exec
  next valid => exact False.elim (bad valid)
  next => exact exec

/-- The positive branch checks the remaining gas and supplies the
    concrete machine state and remaining fuel at the continuation PC. -/
theorem Ready.accepted (h : Ready s p coin other tail)
    (small : (Pure.input s).data.length < modulus) (fuel : Nat) (budget : gas s < fuel)
    (ok : Pass p coin tail s) :
    let t := after p coin tail s
    if gas s < 2 + price s coin ∨ gas t < 41 then reference s fuel = .error .OutOfGass
    else ∃ u k, Pure.Ready V1.code (Pure.input s)
      ⟨s.machineState.pc.toNat+17, tail.map UInt256.toNat, t.machineState.memory.data.toList⟩ u ∧
      Pure.Untouched t u ∧ gas u = gas t - 41 ∧ gas u < k ∧ reference s fuel = reference u k := by
  have exec := h.validate small fuel budget
  dsimp only
  by_cases low : gas s < 2 + price s coin
  · rw [ite_eq_left (Or.inl low)]
    rwa [ite_eq_left low] at exec
  rw [ite_eq_right low] at exec
  simp only [low,false_or]
  unfold Gate at exec
  dsimp only at exec
  split at exec
  next => exact exec
  next invalid => exact False.elim (invalid ok)

end FormalEVM.Bridge.ERC20.Pool
