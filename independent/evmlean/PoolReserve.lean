import PoolBudget
import PoolComplete
import FormalEVM.V1.CommitLive

/-! Progress through both CALL sites and the final persistent writes. -/
namespace FormalEVM.Bridge.ERC20.Pool
open Ethereum (State UInt256 AccountAddress)
open FormalEVM.EVM
open FormalEVM.V1 (Packet Asset)
open FormalEVM.V1.Commit (reserve seedFee)
open FormalEVM.DSL.Examples.V1 (Direction)
set_option maxHeartbeats 1350000
set_option maxRecDepth 18000

variable {s : State} {st : Storage.State} {a b a' b' : DSL.State}
  {ka kb : Token.Scope} {cost need extra pc gap pos : Nat}
  {p q : Packet} {coin other : AccountAddress} {payload : List Nat}
  {done : State → Result → Prop} {out : Result}

def Success (out : Result) := ∃ t data, out = .ok (.success t data)

def fundedCost (cost : Nat) := cost + 75000 + reserve

theorem Schedule.funded
    (h : Schedule s st cost extra pc p q coin other payload pos gap done out)
    (rw : s.executionEnv.perm = true) (depth : s.executionEnv.depth < 1024)
    (validA : Asset a) (validB : Asset b)
    (startA : Book ka s.accountMap coin a) (startB : Book kb s.accountMap other b)
    (keysA : Tracks ka p.sender.val) (keysB : Tracks kb q.sender.val)
    (left : coin ≠ 256) (right : other ≠ 256)
    (permitA : Authorized p a a') (permitB : Authorized q b b')
    (setup : extra ≤ 40) (span : gap ≤ 39)
    (funds : fundedCost cost ≤ gas s) :
    ∃ v, reserve ≤ gas v ∧ done v out := by
  unfold fundedCost at funds
  unfold Schedule at h
  rw [ite_eq_right (by omega : ¬gas s < cost+100),ite_eq_right (not_not.mpr rw),
      ite_eq_right (by omega : ¬gas s < cost+100+(24+extra))] at h
  obtain ⟨u,tail,locked,remA,_,_,ha,trace⟩ := h
  have owner : s.executionEnv.codeOwner = 256 := by rw [←locked.env,locked.mounted.self]
  have bookA := startA.same (locked.other coin (by rw [owner];exact left))
  have room : u.executionEnv.depth < 1024 := by rw [locked.env]; exact depth
  obtain ⟨chargedA,passA,spentA⟩ :=
    ha.funded locked.writable room validA bookA keysA permitA (by omega)
  dsimp only [Trace] at trace
  rw [ite_eq_right (Nat.not_lt_of_ge chargedA),ite_eq_right (not_not.mpr passA),
    ite_eq_right (by omega : ¬gas (after p coin tail u) < 41+gap)] at trace
  obtain ⟨w,hb,sw,remB,_,rest⟩ := trace
  have perm : w.executionEnv.perm = true := by rw [sw.env]; exact locked.writable
  have roomB : w.executionEnv.depth < 1024 := by rw [sw.env]; exact room
  have bookB : Book kb w.accountMap other b := startB.same (by
    rw [sw.accounts,ha.isolated.2.1,locked.other other (by rw [owner];exact right)])
  obtain ⟨chargedB,passB,spentB⟩ := hb.funded perm roomB validB bookB keysB permitB
    (by unfold reserve at funds; omega)
  rw [ite_eq_right (Nat.not_lt_of_ge chargedB),ite_eq_right (not_not.mpr passB),
    ite_eq_right (by omega : ¬gas (after q other tail w) < 41)] at rest
  obtain ⟨v,_,_,rem,_,finish⟩ := rest
  exact ⟨v,by omega,finish⟩

theorem Settled.funded {data : Bytes} (h : Settled s cost need extra data st out)
    (bound : max need (cost+100+extra) ≤ reserve) (funds : reserve ≤ gas s) :
    Success out := by
  rw [Settled,ite_eq_right (Nat.not_lt_of_ge (bound.trans funds))] at h
  obtain ⟨_,t,bytes,ok,_⟩ := h
  exact ⟨t,bytes,ok⟩

theorem seedSettlement.funded {i : Input} (h : seedSettlement i s out)
    (funds : reserve ≤ gas s) : Success out :=
  h.2.funded (V1.Commit.seedBound _ _ _) funds

private theorem cap (e : Storage.Env) (st : Storage.State)
    (d : Direction) (x y dx dy : Nat) :
    let bill := exchangeFee e st d x y dx dy
    max bill.need (bill.cost + 100 + 18) ≤ reserve := by
  have b := (Storage.Meter.fixedWithin (23+2012+V1.Commit.packCost d)).seq
    (Storage.Meter.putWithin st e 0 (tradeWord d x y dx dy))
  have bound := ((b.seq (Storage.Meter.fixedWithin 6)).seq (Storage.Meter.fixedWithin 118)).2
  exact Nat.le_trans bound (by cases d <;> decide)

theorem tradeSettlement.funded {d : Direction} {buy : Bool} {x y dx dy : Nat}
    (h : tradeSettlement d buy x y dx dy s out) (funds : reserve ≤ gas s) :
    Success out :=
  h.2.funded (cap _ _ d x y dx dy) funds

end FormalEVM.Bridge.ERC20.Pool
