import PoolAssets
import PoolClosed
import FormalEVM.V1.Restore

/-! Successful returns require two validated calls. The two token states
    and the state's chronological log are recovered in the same account map. -/
namespace FormalEVM.Bridge.ERC20.Pool
open Ethereum (State UInt256 AccountAddress)
open FormalEVM.EVM
open FormalEVM.V1 (Packet Asset StorageRep)
set_option maxHeartbeats 1500000
set_option maxRecDepth 17000

variable {s u t v : State} {st : Storage.State} {z a b : DSL.State}
  {ka kb : Token.Scope} {data : ByteArray} {cost need pc extra gap pos : Nat}
  {p q : Packet} {coin other : AccountAddress} {payload : List Nat}
  {done : State → Result → Prop}

theorem Denied.impossible (h : Denied cost need (.ok (.success t data))) : False := by
  unfold Denied at h
  split at h
  · contradiction
  · obtain ⟨_,r,_⟩ := h; cases r

theorem stored (h : Slots.Mirror s st) (same : Preserved s u) (k : UInt256) :
    (Slots.project u).current k.toNat = st.current k.toNat := by
  obtain ⟨user,eq⟩ := h.existsOwner
  rw [(same.owner h).current k,h.current k,Slots.owner eq,Slots.owner (same.pool.trans eq)]

theorem represented (h : Slots.Mirror s st) (same : Preserved s u) (rep : StorageRep st z) :
    StorageRep (Slots.project u) z :=
  rep.stable (stored h same ⟨0⟩) (stored h same ⟨1⟩) (stored h same ⟨2⟩)

structure Payments (p q : Packet) (coin other : AccountAddress)
    (ka kb : Token.Scope) (a b a' b' : DSL.State)
    (start : List Storage.Log) (v : State) : Prop where
  first : Book ka v.accountMap coin a'
  second : Book kb v.accountMap other b'
  logs : ∃ middle, Paid coin p a a' start middle ∧ Paid other q b b' middle (journal v)

/-- Inverting the entire execution, including nested low gas, rejected
    replies and the continuation after the two successful child calls. -/
theorem Schedule.succeeds
    (h : Schedule s st cost extra pc p q coin other payload pos gap done (.ok (.success t data)))
    (rep : StorageRep st z) (validA : Asset a) (validB : Asset b)
    (startA : Book ka s.accountMap coin a) (startB : Book kb s.accountMap other b)
    (keysA : Tracks ka p.sender.val) (keysB : Tracks kb q.sender.val)
    (left : coin ≠ 256) (right : other ≠ 256) :
    ∃ v a' b', s.executionEnv.perm = true ∧ v.executionEnv = s.executionEnv ∧
      StorageRep (Slots.project v) z ∧ Payments p q coin other ka kb a b a' b' st.logs v ∧
      done v (.ok (.success t data)) := by
  unfold Schedule at h
  split at h
  · contradiction
  split at h
  · contradiction
  split at h
  · contradiction
  obtain ⟨u,tail,locked,_,_,_,ha,trace⟩ := h
  dsimp only [Trace] at trace
  split at trace
  · contradiction
  split at trace
  · exact False.elim (Denied.impossible (cost:=gas (after p coin tail u)) (need:=46) trace)
  rename_i acceptedA
  split at trace
  · contradiction
  obtain ⟨w,hb,sw,_,_,rest⟩ := trace
  split at rest
  · contradiction
  split at rest
  · exact False.elim (Denied.impossible (cost:=gas (after q other tail w)) (need:=46) rest)
  rename_i acceptedB
  split at rest
  · contradiction
  obtain ⟨v,_,sv,_,keep,finish⟩ := rest
  have owner : s.executionEnv.codeOwner = 256 := by rw [←locked.env,locked.mounted.self]
  obtain ⟨a',afterA,paidA⟩ := ha.paid locked.writable validA
    (startA.same (locked.other coin (by rw [owner]; exact left))) keysA (not_not.mp acceptedA)
  have perm : w.executionEnv.perm = true := by rw [sw.env]; exact locked.writable
  obtain ⟨b',afterB,paidB⟩ := hb.paid perm validB (startB.same (by
    rw [sw.accounts,ha.isolated.2.1,locked.other other (by rw [owner];exact right)]))
    keysB (not_not.mp acceptedB)
  refine ⟨v,a',b',by rw [←locked.env,locked.writable],keep.env.trans locked.env,
    represented locked.installed keep rep,⟨?_,?_,?_⟩,finish⟩
  · exact afterA.same (by rw [sv.accounts,hb.isolated.2.1,sw.accounts])
  · rw [sv.accounts]; exact afterB
  · refine ⟨journal w,?_,?_⟩
    · rw [locked.installed.logs,show journal w = journal (after p coin tail u) by
        unfold journal; rw [sw.substate]]
      exact paidA
    · rw [show journal v = journal (after q other tail w) by unfold journal; rw [sv.substate]]
      exact paidB

theorem Settled.result {d : Bytes}
    (h : Settled v cost need extra d st (.ok (.success t data))) :
    data.data.toList = d ∧ Slots.Mirror t st ∧ t.executionEnv = v.executionEnv ∧
    ∀ c, c ≠ v.executionEnv.codeOwner → t.accountMap.get? c = v.accountMap.get? c := by
  unfold Settled at h
  split at h
  · contradiction
  obtain ⟨u,_,_,eq,bytes,_,hist,_,same,hu⟩ := h
  cases eq
  refine ⟨bytes,hist,hu.env.trans same.env,fun c ne => ?_⟩
  have diff : c ≠ u.executionEnv.codeOwner := by rw [same.env];exact ne
  rw [hu.other c diff,markedOther _ _ c diff,same.other c ne]

end FormalEVM.Bridge.ERC20.Pool
