import FormalEVM.Token.Decode
import FormalEVM.Token.Reads
import FormalEVM.Token.Insufficient
import FormalEVM.Token.AddressErrors

/- Paths through the transferFrom entry, up to the shared move block.
   A zero quantity skips both the read and write. An unlimited allowance
   is touched but never written. A bounded allowance can trigger the
   SSTORE stipend check even when the net fee is less than 2300. -/
namespace FormalEVM.Token.From
open EVM
set_option maxRecDepth 12000
set_option maxHeartbeats 600000

variable (i : Input) (e : Storage.Env) (s : Storage.State)

local notation "src" => arg i 4
local notation "dst" => arg i 36
local notation "n" => arg i 68
local notation "key" => allowanceSlot src e.caller
local notation "mem" => write 32 e.caller ++ write 32 (allowanceRoot src)
local notation "readFee" => Storage.sloadCost (s.warm key)

private theorem start (ok : Decodes .transferFrom i) :
    Storage.Plain code i e {} s 141 ⟨if n = 0 then 604 else 443,[n,src,dst],[]⟩ s := by
  have pre : Storage.Plain code i e {} s 116 ⟨434,[src,dst],[]⟩ s := .ofPure (decoded ok)
  refine Storage.join (k := 25) pre ?_
  refine Storage.first (g := 3) (b := ⟨436,[68,src,dst],[]⟩) (t := s) rfl (by simp) ?_
  refine Storage.first (g := 3) (b := ⟨437,[n,src,dst],[]⟩) (t := s) rfl (by simp) ?_
  refine Storage.first (g := 3) (b := ⟨438,[n,n,src,dst],[]⟩) (t := s) rfl (by simp) ?_
  refine Storage.first (g := 3) (b := ⟨439,[flag (n = 0),n,src,dst],[]⟩) (t := s) rfl (by simp) ?_
  refine Storage.first (g := 3) (b := ⟨442,[604,flag (n = 0),n,src,dst],[]⟩) (t := s) rfl (by simp) ?_
  exact Storage.one (Storage.branchFlag rfl (by rw [destinations]; decide)) (by simp)

private theorem ownerGuard (ok : Decodes .transferFrom i) (nz : n = 0) :
    Storage.Plain code i e {} s 161 ⟨if src = 0 then 52 else 610,[n,src,dst],[]⟩ s := by
  have pre := start i e s ok
  rw [ite_eq_left nz] at pre
  refine Storage.join (k := 20) pre ?_
  refine Storage.first (g := 1) (b := ⟨605,[n,src,dst],[]⟩) (t := s) rfl (by simp) ?_
  refine Storage.first (g := 3) (b := ⟨606,[src,n,src,dst],[]⟩) (t := s) rfl (by simp) ?_
  refine Storage.first (g := 3) (b := ⟨607,[flag (src = 0),n,src,dst],[]⟩) (t := s) rfl (by simp) ?_
  refine Storage.first (g := 3) (b := ⟨609,[52,flag (src = 0),n,src,dst],[]⟩) (t := s) rfl (by simp) ?_
  exact Storage.one (Storage.branchFlag rfl (by rw [destinations]; decide)) (by simp)

private theorem callerGuard (ok : Decodes .transferFrom i) (nz : n = 0) (good : src ≠ 0) :
    Storage.Plain code i e {} s 179 ⟨if e.caller = 0 then 61 else 615,[n,src,dst],[]⟩ s := by
  have pre := ownerGuard i e s ok nz
  rw [ite_eq_right good] at pre
  refine Storage.join (k := 18) pre ?_
  refine Storage.first (g := 2) (b := ⟨611,[e.caller,n,src,dst],[]⟩) (t := s) rfl (by simp) ?_
  refine Storage.first (g := 3) (b := ⟨612,[flag (e.caller = 0),n,src,dst],[]⟩) (t := s) rfl (by simp) ?_
  refine Storage.first (g := 3) (b := ⟨614,[61,flag (e.caller = 0),n,src,dst],[]⟩) (t := s) rfl (by simp) ?_
  exact Storage.one (Storage.branchFlag rfl (by rw [destinations]; decide)) (by simp)

private theorem revertAt {last : Frame} {t : Storage.State} {cost : Nat} {d : Bytes}
    (path : Storage.Plain code i e {} s cost last t)
    (halt : Storage.step code i e last t = .halt 0 true d) (gas : Nat) :
    Storage.run code i e gas s = ((Bill.mk cost true d).settle gas,s) := by
  rw [Storage.stop path halt]
  by_cases h : gas < cost <;> simp [Bill.settle,h]

theorem badOwner (ok : Decodes .transferFrom i) (zero : n = 0) (bad : src = 0) (gas : Nat) :
    Storage.run code i e gas s =
      ((Bill.mk 202 true (write 4 (methodID "ERC20InvalidApprover(address)") ++
        write 32 0)).settle gas, s) := by
  have pre := ownerGuard i e s ok zero
  rw [ite_eq_left bad] at pre
  obtain ⟨last,tail,halt⟩ := invalidApproverPath i e s [n,src,dst] [] (by simp) (by simp)
  exact revertAt i e s (Storage.join pre tail) halt gas

theorem badSpender (ok : Decodes .transferFrom i) (zero : n = 0) (good : src ≠ 0)
    (bad : e.caller = 0) (gas : Nat) :
    Storage.run code i e gas s =
      ((Bill.mk 220 true (write 4 (methodID "ERC20InvalidSpender(address)") ++
        write 32 0)).settle gas, s) := by
  have pre := callerGuard i e s ok zero good
  rw [ite_eq_left bad] at pre
  obtain ⟨last,tail,halt⟩ := invalidSpenderPath i e s [n,src,dst] [] (by simp) (by simp)
  exact revertAt i e s (Storage.join pre tail) halt gas

theorem zero (ok : Decodes .transferFrom i) (nz : n = 0) (good : src ≠ 0)
    (caller : e.caller ≠ 0) :
    Storage.Plain code i e {} s 179 ⟨615,[n,src,dst],[]⟩ s := by
  have pre := callerGuard i e s ok nz good
  rwa [ite_eq_right caller] at pre

private theorem lookup (ok : Decodes .transferFrom i) (pos : n ≠ 0) :
    Storage.Plain code i e {} s 274 ⟨466,[key,key,n,src,dst],mem⟩ s := by
  have pre := start i e s ok
  rw [ite_eq_right pos] at pre
  let m := write 32 src
  let m₁ := m ++ write 32 1
  let w := allowanceRoot src
  let m₂ := m ++ write 32 w
  refine Storage.join (k := 133) pre ?_
  refine Storage.first (g := 3) (b := ⟨444,[src,n,src,dst],[]⟩) (t := s) rfl (by simp) ?_
  refine Storage.first (g := 2) (b := ⟨445,[0,src,n,src,dst],[]⟩) (t := s) rfl (by simp) ?_
  refine Storage.first (g := 6) (b := ⟨446,[n,src,dst],m⟩) (t := s)
    (Storage.mstore («n» := 0) rfl rfl (by decide +kernel) rfl) (by simp) ?_
  refine Storage.first (g := 3) (b := ⟨448,[1,n,src,dst],m⟩) (t := s) rfl (by simp) ?_
  refine Storage.first (g := 3) (b := ⟨450,[32,1,n,src,dst],m⟩) (t := s) rfl (by simp) ?_
  refine Storage.first (g := 6) (b := ⟨451,[n,src,dst],m₁⟩) (t := s)
    (Storage.mstore («n» := 32) rfl rfl (by decide +kernel) rfl) (by simp) ?_
  refine Storage.first (g := 3) (b := ⟨453,[64,n,src,dst],m₁⟩) (t := s) rfl (by simp) ?_
  refine Storage.first (g := 2) (b := ⟨454,[0,64,n,src,dst],m₁⟩) (t := s) rfl (by simp) ?_
  refine Storage.first (g := 42) (b := ⟨455,[w,n,src,dst],m₁⟩) (t := s)
    (Storage.hashPair (a := src) (b := 1) rfl) (by simp) ?_
  refine Storage.first (g := 3) (b := ⟨457,[32,w,n,src,dst],m₁⟩) (t := s) rfl (by simp) ?_
  refine Storage.first (g := 3) (b := ⟨458,[n,src,dst],m₂⟩) (t := s)
    (Storage.mstore («n» := 64) rfl rfl (by decide +kernel) rfl) (by simp) ?_
  refine Storage.first (g := 2) (b := ⟨459,[e.caller,n,src,dst],m₂⟩) (t := s) rfl (by simp) ?_
  refine Storage.first (g := 2) (b := ⟨460,[0,e.caller,n,src,dst],m₂⟩) (t := s) rfl (by simp) ?_
  refine Storage.first (g := 3) (b := ⟨461,[n,src,dst],mem⟩) (t := s)
    (Storage.mstore («n» := 64) rfl rfl (by decide +kernel) rfl) (by simp) ?_
  refine Storage.first (g := 3) (b := ⟨463,[64,n,src,dst],mem⟩) (t := s) rfl (by simp) ?_
  refine Storage.first (g := 2) (b := ⟨464,[0,64,n,src,dst],mem⟩) (t := s) rfl (by simp) ?_
  refine Storage.first (g := 42) (b := ⟨465,[key,n,src,dst],mem⟩) (t := s)
    (Storage.hashPair (a := e.caller) (b := w) rfl) (by simp) ?_
  exact Storage.first (g := 3) (b := ⟨466,[key,key,n,src,dst],mem⟩) (t := s) rfl (by simp) (.refl _ _)

private theorem isMax (ok : Decodes .transferFrom i) {amount : Nat}
    (reads : s.current key = amount) (pos : n ≠ 0) :
    Storage.Plain code i e {} s (274 + readFee + 22)
      ⟨if modulus - 1 - amount = 0 then 718 else 474,[amount,key,n,src,dst],mem⟩ (s.touch key) := by
  have load : Storage.Plain code i e ⟨466,[key,key,n,src,dst],mem⟩ s readFee
      ⟨467,[s.current key,key,n,src,dst],mem⟩ (s.touch key) :=
    Storage.loadStep rfl (by simp)
  rw [reads] at load
  refine Storage.join (Storage.join (lookup i e s ok pos) load) ?_
  let m := modulus - 1 - amount
  let t := s.touch key
  refine Storage.first (g := 3) (b := ⟨468,[amount,amount,key,n,src,dst],mem⟩) (t := t) rfl (by simp) ?_
  refine Storage.first (g := 3) (b := ⟨469,[m,amount,key,n,src,dst],mem⟩) (t := t) rfl (by simp) ?_
  refine Storage.first (g := 3) (b := ⟨470,[flag (m = 0),amount,key,n,src,dst],mem⟩) (t := t) rfl (by simp) ?_
  refine Storage.first (g := 3) (b := ⟨473,[718,flag (m = 0),amount,key,n,src,dst],mem⟩) (t := t) rfl (by simp) ?_
  exact Storage.one (Storage.branchFlag rfl (by rw [destinations]; decide)) (by simp)

theorem infinite (ok : Decodes .transferFrom i) {amount : Nat}
    (reads : s.current key = amount) (pos : n ≠ 0) (unlimited : amount = 2^256-1) :
    Storage.Plain code i e {} s (312 + readFee) ⟨615,[n,src,dst],mem⟩ (s.touch key) := by
  have pre := isMax i e s ok reads pos
  have maxed : modulus - 1 - amount = 0 := Nat.sub_eq_zero_of_le (Nat.le_of_eq unlimited.symm)
  rw [ite_eq_left maxed] at pre
  rw [show 312 + readFee = 274 + readFee + 22 + 16 by omega]
  refine Storage.join pre ?_
  let t := s.touch key
  refine Storage.first (g := 1) (b := ⟨719,[amount,key,n,src,dst],mem⟩) (t := t) rfl (by simp) ?_
  refine Storage.first (g := 2) (b := ⟨720,[key,n,src,dst],mem⟩) (t := t) rfl (by simp) ?_
  refine Storage.first (g := 2) (b := ⟨721,[n,src,dst],mem⟩) (t := t) rfl (by simp) ?_
  refine Storage.first (g := 3) (b := ⟨724,[615,n,src,dst],mem⟩) (t := t) rfl (by simp) ?_
  exact Storage.one (Storage.jump rfl (by rw [destinations]; decide)) (by simp)

private theorem bounded (ok : Decodes .transferFrom i) {amount : Nat}
    (reads : s.current key = amount) (pos : n ≠ 0) (finite : amount < 2^256-1) :
    Storage.Plain code i e {} s (318 + readFee)
      ⟨if amount < n then 97 else 480,[amount,key,n,src,dst],mem⟩ (s.touch key) := by
  have pre := isMax i e s ok reads pos
  have cap : modulus - 1 - amount ≠ 0 := Nat.ne_of_gt (Nat.sub_pos_of_lt finite)
  rw [ite_eq_right cap] at pre
  rw [show 318 + readFee = 274 + readFee + 22 + 22 by omega]
  refine Storage.join pre ?_
  let t := s.touch key
  refine Storage.first (g := 3) (b := ⟨475,[n,amount,key,n,src,dst],mem⟩) (t := t) rfl (by simp) ?_
  refine Storage.first (g := 3) (b := ⟨476,[amount,n,amount,key,n,src,dst],mem⟩) (t := t) rfl (by simp) ?_
  refine Storage.first (g := 3) (b := ⟨477,[flag (amount < n),amount,key,n,src,dst],mem⟩) (t := t) rfl (by simp) ?_
  refine Storage.first (g := 3) (b := ⟨479,[97,flag (amount < n),amount,key,n,src,dst],mem⟩) (t := t) rfl (by simp) ?_
  exact Storage.one (Storage.branchFlag rfl (by rw [destinations]; decide)) (by simp)

theorem low (ok : Decodes .transferFrom i) {amount : Nat}
    (reads : s.current key = amount) (lack : amount < n) (gas : Nat) :
    Storage.run code i e gas s =
      ((Bill.mk (373 + readFee) true (write 4 (methodID "ERC20InsufficientAllowance(address,uint256,uint256)") ++
        write 32 e.caller ++ write 32 amount ++ write 32 n)).settle gas, s) := by
  have fit : n < 2^256 := read_lt 32 _
  have pre := bounded i e s ok reads (by omega) (by omega)
  rw [ite_eq_left lack] at pre
  obtain ⟨last,tail,halt⟩ := lowAllowancePath i e (s.touch key) amount key n src dst e.caller (allowanceRoot src)
  rw [show 373 + readFee = 318 + readFee + 55 by omega]
  exact revertAt i e s (Storage.join pre tail) halt gas

private theorem spend (ok : Decodes .transferFrom i) {amount : Nat}
    (reads : s.current key = amount) (pos : n ≠ 0)
    (enough : n ≤ amount) (finite : amount < 2^256-1) :
    Storage.Plain code i e {} s (330 + readFee)
      ⟨484,[key,amount-n,n,src,dst],mem⟩ (s.touch key) := by
  have pre := bounded i e s ok reads pos finite
  rw [ite_eq_right (Nat.not_lt_of_ge enough)] at pre
  have balance : (amount + modulus - n) % modulus = amount - n := by
    rw [Nat.add_comm, Nat.add_sub_assoc enough, Nat.add_mod_left]
    exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (by unfold modulus; omega))
  rw [show 330 + readFee = 318 + readFee + 12 by omega]
  refine Storage.join pre ?_
  let t := s.touch key
  refine Storage.first (g := 3) (b := ⟨481,[n,amount,key,n,src,dst],mem⟩) (t := t) rfl (by simp) ?_
  refine Storage.first (g := 3) (b := ⟨482,[amount,n,key,n,src,dst],mem⟩) (t := t) rfl (by simp) ?_
  refine Storage.first (g := 3) (b := ⟨483,[amount-n,key,n,src,dst],mem⟩) (t := t) ?_ (by simp) ?_
  · apply Storage.step_next
    change Action.next 3 ⟨483,[(amount + modulus - n) % modulus,key,n,src,dst],mem⟩ = _
    rw [balance]
  exact Storage.one rfl (by simp)

theorem staticFail (ok : Decodes .transferFrom i) {amount : Nat}
    (reads : s.current key = amount) (pos : n ≠ 0)
    (enough : n ≤ amount) (finite : amount < 2^256-1) (ro : e.static = true) (gas : Nat) :
    Storage.run code i e gas s = (.exception,s) :=
  Storage.fail (spend i e s ok reads pos enough finite) (Storage.staticWrite rfl ro) gas

theorem debit (ok : Decodes .transferFrom i) {amount : Nat}
    (reads : s.current key = amount) (pos : n ≠ 0)
    (enough : n ≤ amount) (finite : amount < 2^256-1) (rw : e.static = false) :
    let writeFee := Storage.writePrice (s.touch key) e key (amount-n)
    Storage.Path code i e {} s (330 + readFee + writeFee + 11)
      (330 + readFee + max 2301 (writeFee + 11))
      ⟨615,[n,src,dst],mem⟩ ((s.touch key).store e key (amount-n)) := by
  let t := (s.touch key).store e key (amount-n)
  let w := Storage.writePrice (s.touch key) e key (amount-n)
  have store : Storage.Path code i e ⟨484,[key,amount-n,n,src,dst],mem⟩ (s.touch key)
      w (max 2301 w) ⟨485,[n,src,dst],mem⟩ t :=
    Storage.writeStep rfl rw (by simp)
  have tail : Storage.Plain code i e ⟨485,[n,src,dst],mem⟩ t 11
      ⟨615,[n,src,dst],mem⟩ t := by
    refine Storage.first (g := 3) (b := ⟨488,[615,n,src,dst],mem⟩) (t := t) rfl (by simp) ?_
    exact Storage.one (Storage.jump rfl (by rw [destinations]; decide)) (by simp)
  have path := ((spend i e s ok reads pos enough finite).trans store).trans tail
  rw [show max (max (330 + readFee) (330 + readFee + max 2301 w)) (330 + readFee + w + 11)
       = 330 + readFee + max 2301 (w + 11) by omega] at path
  exact path

end FormalEVM.Token.From
