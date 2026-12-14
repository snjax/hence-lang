import TokenPass
namespace FormalEVM.Bridge.ERC20.Pool
open Ethereum (State UInt256 AccountAddress)
open FormalEVM.EVM
open FormalEVM.V1 (Packet)
open Slots.Token.Runtime (rt)
open Pure.Client (Span)
open Pure.Static (price)
set_option maxHeartbeats 800000
set_option maxRecDepth 9000

variable {s : State} {p q : Packet} {coin other : AccountAddress} {tail : List UInt256}
  {pc fee fuel : Nat} {i : Input}

private theorem unique (n : Nat) {a b : Bytes} (la : n ≤ a.length) (lb : n ≤ b.length)
    (eq : EVM.read n a = EVM.read n b) : a.take n = b.take n := by
  induction n generalizing a b with
  | zero => simp
  | succ n ih =>
    cases a with
    | nil => contradiction
    | cons a as' =>
      cases b with
      | nil => contradiction
      | cons b bs =>
        simp only [EVM.read,List.headD_cons,List.tail_cons] at eq
        have head := congrArg (fun x => x / 256^n) eq
        rw [Nat.mul_comm a.toNat,Nat.mul_comm b.toNat,
          Nat.mul_add_div (by positivity),Nat.mul_add_div (by positivity),
          Nat.div_eq_of_lt (read_lt _ _),Nat.div_eq_of_lt (read_lt _ _),
          Nat.add_zero,Nat.add_zero] at head
        have h : a = b := UInt8.toNat_inj.mp head
        subst b
        simp only [List.take_succ_cons]
        rw [ih (Nat.le_of_succ_le_succ la) (Nat.le_of_succ_le_succ lb) (Nat.add_left_cancel eq)]

theorem Ready.acceptedMemory (h : Ready s p coin other tail) (ok : Pass p coin tail s) :
    (after p coin tail s).machineState.memory.data.toList = write 32 1 ++ p.tail := by
  let d := (raw p coin tail s).2.2.2.2
  let a := (d.write 0 s.machineState.memory 0 (count d)).data.toList
  have old : s.machineState.memory.data.toList.length = 128 := by rw [h.memory,p.memory_length]
  have v : EVM.read 32 a = 1 := ok.2.2
  have lo : 32 ≤ (UInt256.ofNat d.size).toNat := ok.2.1
  have size : count d = 32 := by
    have enough : (⟨32⟩ : UInt256) ≤ UInt256.ofNat d.size := lo
    unfold count
    rw [show min (⟨32⟩ : UInt256) (UInt256.ofNat d.size) =
      if (⟨32⟩ : UInt256) ≤ UInt256.ofNat d.size then ⟨32⟩ else UInt256.ofNat d.size from rfl,
      ite_eq_left enough]
    rfl
  have full : 32 ≤ d.data.toList.length := by
    rw [ByteArray.length_toList,←size]; exact (short d).2
  have expr : a = d.data.toList.take 32 ++ p.tail := by
    unfold a
    rw [copied _ _ old,size,h.memory,Packet.memory]
    congr 1
  have width : (d.data.toList.take 32).length = 32 := by rw [List.length_take,min_eq_left full]
  have right : a.drop 32 = p.tail := by
    rw [expr]
    simpa only [width] using List.drop_left (l₁:=d.data.toList.take 32) (l₂:=p.tail)
  have length : 32 ≤ a.length := by rw [expr,List.length_append,width]; omega
  have left := unique 32 (a:=a) (b:=write 32 1) length (by simp) (by rw [v,read_write])
  rw [List.take_of_length_le (by simp : (write 32 1).length ≤ 32)] at left
  change a = _
  exact (List.take_append_drop 32 a).symm.trans (by rw [left,right])

def start (pc : Nat) (p : Packet) (coin : AccountAddress) (tail : List UInt256) : Frame :=
  ⟨pc,coin.val::0::28::p.size::0::32::tail.map UInt256.toNat,p.memory⟩

theorem mkReady (u : Pure.Ready V1.code i (start pc p coin tail) s)
    (route : Route pc p.collect coin other) (sender : s.executionEnv.source = p.sender)
    (pool : s.executionEnv.codeOwner = p.pool) (self : s.executionEnv.codeOwner = 256)
    (height : tail.length ≤ 6) (amount : p.amount < modulus)
    (a : Pure.Installed s.accountMap coin rt) (b : Pure.Installed s.accountMap other rt) :
    Ready s p coin other tail := by
  obtain ⟨pos,stack,mem⟩ := Frame.mk.inj u.projected
  refine ⟨u.installed,pos.symm ▸ route,sender,pool,self,?_,height,?_,mem,amount,a,b⟩
  · apply List.map_injective_iff.mpr (show Function.Injective UInt256.toNat
      from fun x y => (Word.eq_nat x y).mpr)
    have price : p.size < modulus := by
      cases p with
      | mk collect => cases collect <;> simp only [Packet.size,Packet.method,Token.header,Bool.false_eq_true,↓reduceIte] <;> decide
    have coinLt : coin.val < modulus := Nat.lt_trans coin.isLt (by decide)
    rw [stack]
    simp only [List.map_cons,site,Site.inputs,UInt256.toNat_ofNat_of_lt price,
      UInt256.toNat_ofNat_of_lt coinLt]
    rfl
  · have active : s.machineState.activeWords.toNat = words p.memory.length := u.active
    rw [p.memory_length] at active
    exact (Word.eq_nat _ _).mpr active

/-- A verified interval linking two calls. The target and the untouched
    token trade places, and the pool remains the sender to both. -/
structure Link (s : State) (p q : Packet) (coin other : AccountAddress)
    (tail : List UInt256) (pc fee : Nat) : Prop where
  route : Route pc q.collect other coin
  sender : p.sender = q.sender
  pool : p.pool = q.pool
  amount : q.amount < modulus
  run : Span V1.code (Pure.input s)
    ⟨s.machineState.pc.toNat+17,tail.map UInt256.toNat,write 32 1 ++ p.tail⟩ fee
    (start pc q other tail)

theorem Ready.secondCall (h : Ready s p coin other tail) (small : (Pure.input s).data.length < modulus)
    (next : Link s p q coin other tail pc fee) (ok : Pass p coin tail s)
    (fuel : Nat) (budget : gas s < fuel) :
    let t := after p coin tail s
    if gas s < 2 + price s coin ∨ gas t < 41+fee then reference s fuel = .error .OutOfGass
    else ∃ (u : State) (k : Nat), u.machineState.pc.toNat = pc ∧ Ready u q other coin tail ∧ Pure.Untouched t u ∧
      gas u = gas t - (41+fee) ∧ gas u < k ∧ reference s fuel = reference u k := by
  have accepted := h.accepted small fuel budget ok
  dsimp only at accepted ⊢
  split at accepted
  next low =>
    rw [ite_eq_left (by omega)]
    exact accepted
  obtain ⟨v,n,front,same,left,gasV,e⟩ := accepted
  rw [h.acceptedMemory ok] at front
  have advanced := next.run.run front gasV
  split at advanced
  next short =>
    rw [ite_eq_left (by omega)]
    exact e.trans advanced
  next funded =>
    rw [ite_eq_right (by omega)]
    obtain ⟨u,k,back,unchanged,paid,gasU,f⟩ := advanced
    have kept : Pure.Untouched (after p coin tail s) u :=
      ⟨unchanged.accounts.trans same.accounts,unchanged.substate.trans same.substate,
       unchanged.env.trans same.env⟩
    have env : u.executionEnv = s.executionEnv := kept.env
    refine ⟨u,k,(Frame.mk.inj back.projected).1,mkReady back next.route ?_ ?_ ?_ h.height next.amount ?_ ?_,
      kept,by omega,gasU,e.trans f⟩
    · rw [env,h.caller,next.sender]
    · rw [env,h.pool,next.pool]
    · rw [env,h.self]
    · rw [kept.accounts]; exact h.isolated.2.2.2
    · rw [kept.accounts]; exact h.isolated.2.2.1

end FormalEVM.Bridge.ERC20.Pool
