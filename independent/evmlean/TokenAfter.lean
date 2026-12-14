import TokenGate

/-! Composition of GAS, the nested ERC-20 call and validation of the
    returned bytes in the pool's EVMLean execution. -/
namespace FormalEVM.Bridge.ERC20.Pool
open Ethereum (State UInt256 AccountAddress)
open FormalEVM.EVM
open FormalEVM.V1 (Packet)
open Pure.Static (price grant)
open Slots.Message
set_option maxHeartbeats 1000000
set_option maxRecDepth 9000

variable {s : State} {p : Packet} {coin other : AccountAddress} {tail : List UInt256}

private theorem maxGas {fuel gas left : Nat} {cpu : Frame} {s entry : Storage.State}
    {code i e r d} (h : (Storage.drive code i e entry fuel gas cpu s).1 = .done r d left) :
    left ≤ gas := by
  induction fuel generalizing gas cpu s with
  | zero => contradiction
  | succ n ih =>
    rw [Storage.drive] at h
    cases act : Storage.step code i e cpu s <;> rw [act] at h <;> simp only at h
    case unsupported => contradiction
    case exception => contradiction
    case halt =>
      split at h
      · contradiction
      · cases h; exact Nat.sub_le _ _
    case next =>
      split at h
      · contradiction
      · exact Nat.le_trans (ih h) (Nat.sub_le _ _)

private theorem returns {q : Request} {code : Bytes} (settled : Settles q code (q.localRun code)) :
    q.send.2.1.toNat ≤ q.gas.toNat := by
  generalize e : q.localRun code = x at settled
  rcases x with ⟨res,st⟩
  have eq := congrArg Prod.fst e
  unfold Request.localRun Storage.run at eq
  match res with
  | .exception => rw [settled.2.2]; exact Nat.zero_le _
  | .unsupported => exact False.elim settled
  | .done true .. =>
    obtain ⟨_,_,left,_,send⟩ := settled
    rw [send]
    exact left.le.trans (maxGas eq)
  | .done false .. =>
    obtain ⟨t,left,_,_,_,_,send⟩ := settled
    rw [send]
    exact left.le.trans (maxGas eq)

private theorem bounded {c : Site} {perm : Bool} (h : c.Checked s perm) :
    (c.reply s perm).2.1.toNat ≤ grant s c.target := by
  unfold Site.reply
  have fit : (UInt256.ofNat (grant s c.target)).toNat = grant s c.target :=
    UInt256.toNat_ofNat_of_lt (Pure.Static.fits _ _)
  split
  · exact (returns h.machine).trans fit.le
  · exact fit.le

private theorem floorPrice (s : State) (coin : AccountAddress) :
    100 ≤ price s coin := by unfold price; split <;> decide

def raw (p : Packet) (coin : AccountAddress) (tail : List UInt256) (s : State) :=
  (site p coin tail).reply (atCall s) s.executionEnv.perm

theorem Ready.budget (h : Ready s p coin other tail) :
    gas (after p coin tail s) ≤ gas s - 102 := by
  let c := site p coin tail
  change ((s.machineState.gasAvailable.subNat 2).subNat
    (grant (atCall s) c.target + price (atCall s) c.target -
      (c.reply (atCall s) s.executionEnv.perm).2.1.toNat)).toNat ≤ _
  rw [Ethereum.Sat256.subNat_toNat,Ethereum.Sat256.subNat_toNat]
  have funds : (c.reply (atCall s) s.executionEnv.perm).2.1.toNat ≤
      grant (atCall s) c.target := bounded h.callStep
  have := floorPrice (atCall s) c.target
  unfold gas
  omega

def count (b : ByteArray) := (min (⟨32⟩ : UInt256) (UInt256.ofNat b.size)).toNat

private theorem short (d : ByteArray) : count d ≤ 32 ∧ count d ≤ d.size := by
  have len : (UInt256.ofNat d.size).toNat ≤ d.size := Nat.mod_le _ _
  unfold count
  have eq : min (⟨32⟩ : UInt256) (UInt256.ofNat d.size) =
      if (⟨32⟩ : UInt256) ≤ UInt256.ofNat d.size then ⟨32⟩ else UInt256.ofNat d.size := rfl
  rw [eq]
  split
  next yes =>
    change 32 ≤ (UInt256.ofNat d.size).toNat at yes
    exact ⟨Nat.le_refl _,yes.trans len⟩
  next no =>
    change ¬32 ≤ (UInt256.ofNat d.size).toNat at no
    exact ⟨by omega,len⟩

theorem copied (d m : ByteArray) (old : m.data.toList.length = 128) :
    (d.write 0 m 0 (count d)).data.toList =
      d.data.toList.take (count d) ++ m.data.toList.drop (count d) := by
  have orig : m.size = 128 := by rw [← ByteArray.length_toList,old]
  obtain ⟨width,len⟩ := short d
  by_cases hz : count d = 0
  · simp [hz,ByteArray.write]
  have bound : count d ≤ m.size := by omega
  have nz : ¬0 ≥ d.size := by omega
  have zeros : ByteArray.zeroes 0 = .empty := rfl
  simp only [ByteArray.write, hz,nz,↓reduceIte,Nat.sub_zero,Nat.zero_add,
    min_eq_left len,min_eq_right bound,Nat.sub_self,zeros,Nat.add_zero,
    ByteArray.copySlice_eq_append,ByteArray.toList_data_append,ByteArray.toList_extract,
    List.nil_append, List.take_zero, List.drop_zero]
  simp [zeros]
  rw [min_eq_left len]
  apply List.take_of_length_le
  rw [List.length_drop,ByteArray.length_toList]

def flagOf (r : Reply) := if r.2.2.2.1 then 1 else 0

theorem Ready.resumed (h : Ready s p coin other tail) (small : (Pure.input s).data.length < modulus) :
    let t := after p coin tail s
    Pure.Ready V1.code (Pure.input s)
      ⟨s.machineState.pc.toNat+2,flagOf (raw p coin tail s)::tail.map UInt256.toNat,
       t.machineState.memory.data.toList⟩ t ∧
    t.machineState.memory.data.toList.length = 128 := by
  let r := raw p coin tail s
  have old : s.machineState.memory.data.toList.length = 128 := by rw [h.memory,p.memory_length]
  have len : (after p coin tail s).machineState.memory.data.toList.length = 128 := by
    let d := r.2.2.2.2
    change (d.write 0 s.machineState.memory 0 (count d)).data.toList.length = 128
    obtain ⟨width,bound⟩ := short d
    rw [copied _ _ old,List.length_append,List.length_take,List.length_drop,
      ByteArray.length_toList,old]
    omega
  have size : V1.code.length < modulus := by decide +kernel
  refine ⟨⟨h.code,rfl,?_,?_,size,small⟩,len⟩
  · have fits := h.check.fits
    have pc : ((s.machineState.pc + ⟨1⟩) + ⟨1⟩).toNat = s.machineState.pc.toNat+2 := by
      rw [Word.add,Word.add,show (⟨1⟩ : UInt256).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (show s.machineState.pc.toNat+1 < modulus by omega),Nat.mod_eq_of_lt (by omega)]
    unfold frame
    rw [show (after p coin tail s).machineState.pc.toNat = s.machineState.pc.toNat+2 from pc]
    congr 1
    · change ((if !r.2.2.2.1 then (⟨0⟩ : UInt256) else ⟨1⟩)::tail).map UInt256.toNat =
        flagOf r :: tail.map UInt256.toNat
      rw [List.map_cons]
      unfold flagOf
      cases r.2.2.2.1 <;> rfl
  · change s.machineState.activeWords.toNat =
      words (after p coin tail s).machineState.memory.data.toList.length
    rw [len,h.active]
    rfl

/-- Start at GAS and include the actual nested CALL, its output window
    and all checks in V1. Any fuel strictly above the initial gas suffices. -/
theorem Ready.validate (h : Ready s p coin other tail) (small : (Pure.input s).data.length < modulus)
    (fuel : Nat) (budget : gas s < fuel) :
    if gas s < 2 + price s coin then reference s fuel = .error .OutOfGass
    else
      let t := after p coin tail s
      Gate t (Pure.input s) (s.machineState.pc.toNat+2) (flagOf (raw p coin tail s))
        (tail.map UInt256.toNat) t.machineState.memory.data.toList (reference s fuel) := by
  have fee := floorPrice s coin
  match fuel with
  | 0 => omega
  | 1 =>
    rw [ite_eq_left (by omega)]
    have e := h.gasStep
    rw [ite_eq_left (by omega)] at e
    exact Pure.Client.fail e
  | n+2 =>
    rw [h.span n]
    split
    · rfl
    · obtain ⟨f,rfl⟩ : ∃ f, n = f+3 := ⟨n-3,by omega⟩
      obtain ⟨ready,width⟩ := h.resumed small
      have height : (tail.map UInt256.toNat).length ≤ 6 := by simpa using h.height
      exact h.check.run ready height width f (by have := h.budget; omega)

end FormalEVM.Bridge.ERC20.Pool
