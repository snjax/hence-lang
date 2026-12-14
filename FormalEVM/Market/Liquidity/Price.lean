import FormalEVM.Market.Liquidity.Entry
import FormalEVM.Market.Proportion
import FormalEVM.Exchange.Liquidity

namespace FormalEVM.Market.Liquidity
open World World.Execution
open Exchange.Proportion
open EVM (modulus)
open FormalEVM.Token (arg)
set_option maxRecDepth 30000
set_option maxHeartbeats 480000

def cash (p : Process) := p.journal.ledger.balance p.env.owner

def Advances (p : Process) (cost : Nat) (last : EVM.Frame) :=
  Gate.Linear p cost (next p cost last p.journal)

variable {p : Process} {a b c pc shares x y n d bonus ret gas fee₁ fee₂ reserve : Nat}
  {m : Bytes} {xs : List Nat} {q r : EVM.Frame}

theorem Advances.trans (left : Advances p fee₁ q)
    (right : Advances (next p fee₁ q p.journal) fee₂ r) :
    Advances p (fee₁+fee₂) r := by
  unfold Advances at *
  simpa only [next,Nat.sub_sub] using left.trans right

theorem Advances.declined (img : image p = code) (left : Advances p gas ⟨63,xs,m⟩)
    (width : xs.length ≤ 1022) (j : State) : eval j p = Gate.rejected j p (gas+5) := by
  have h : Gate.Deny (image (next p gas ⟨63,xs,m⟩ p.journal)) 63 := by
    rw [show image (next p gas ⟨63,xs,m⟩ p.journal) = code from img]; exact Guards.deny
  exact h.linear left rfl width j

private theorem balance (img : image p = code) (cpu : p.cpu = ⟨pc,xs,m⟩)
    (op : (code[pc]?.getD 0).toNat = 0x47) (width : xs.length < 1024) :
    Advances p 5 ⟨pc+1,cash p::xs,m⟩ := by
  have oc : opcode p = 0x47 := by rw [opcode,img,cpu]; exact op
  have h := step_selfbalance oc
  rw [cpu] at h
  exact Gate.Linear.step h (by decide) (Nat.succ_le_of_lt width)

theorem registryTest (img : image p = code) (cpu : p.cpu = ⟨1568,[x],m⟩) :
    Advances p 19 ⟨if p.env.owner.val = x then 1574 else 63,[],m⟩ := by
  let q := next p 1 ⟨1569,[x],m⟩ p.journal
  let r := next q 2 ⟨1570,[p.env.owner.val,x],m⟩ p.journal
  have a : Advances p 1 ⟨1569,[x],m⟩ := plain img cpu (Paths.fromRegistry _ _ _ x m)
  have op : opcode q = 0x30 := by
    rw [opcode,show image q = code from img]
    exact (show (code[1569]?.getD 0).toNat = 0x30 by decide +kernel)
  have b : Advances q 2 ⟨1570,[p.env.owner.val,x],m⟩ :=
    Gate.Linear.step (step_address op) (by decide) (by change 2 ≤ 1024; decide)
  have path := Paths.registry (input r) (environment r) (localState r) p.env.owner.val x m
  simp only [Proof.xor_zero] at path
  exact a.trans (b.trans (plain (p:=r) img rfl path))

theorem registryYes (img : image p = code) (cpu : p.cpu = ⟨1568,[x],m⟩)
    (same : p.env.owner.val = x) : Advances p 24 ⟨1575,[cash p],m⟩ := by
  have path := registryTest img cpu
  rw [ite_eq_left same] at path
  exact path.trans (balance (pc:=1574) (xs:=[]) img rfl (by decide +kernel) (by decide))

theorem registryNo (img : image p = code) (cpu : p.cpu = ⟨1568,[x],m⟩)
    (diff : p.env.owner.val ≠ x) (j : State) :
    eval j p = Gate.rejected j p 24 := by
  have path := registryTest img cpu
  rw [ite_eq_right diff] at path
  exact path.declined img (by decide) j

theorem sub_exact {x y : Nat} (word : x < modulus) (le : y ≤ x) :
    (x+modulus-y)%modulus = x-y := by
  rw [show x+modulus-y = (x-y)+modulus by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]

theorem addArgs (img : image p = code) (cpu : p.cpu = ⟨1620,[shares],m⟩)
    (room : 32 ≤ m.length) (word : cash p < modulus) (valid : p.env.value ≤ cash p)
    (read : EVM.read 32 m = reserve) :
    Advances p 60 ⟨1329,[reserve,shares,p.env.value,cash p-p.env.value,1,1643,shares],m⟩ := by
  let st := [p.env.value,1,1643,shares]
  let u := next p 9 ⟨1627,st,m⟩ p.journal
  let v := next u 5 ⟨1628,cash p::st,m⟩ p.journal
  have a : Advances p 9 ⟨1627,st,m⟩ := plain img cpu (Paths.addCash _ _ _ shares m)
  have b : Advances u 5 ⟨1628,cash p::st,m⟩ :=
    balance (pc:=1627) (xs:=st) img rfl (by decide +kernel) (by simp [st])
  have c := Paths.addFunded (input v) (environment v) (localState v)
    (cash p) p.env.value 1 1643 shares m
  rw [ite_eq_right (Nat.not_lt_of_le valid)] at c
  have d := Paths.addPrice (input v) (environment v) (localState v)
    (cash p) p.env.value 1 1643 shares m room
  rw [List.drop_zero,read,sub_exact word valid] at d
  exact a.trans (b.trans (plain (p:=v) img rfl (EVM.Storage.join c d)))

theorem removeArgs (img : image p = code) (cpu : p.cpu = ⟨1829,[shares],m⟩)
    (room : 32 ≤ m.length) (read : EVM.read 32 m = reserve) :
    Advances p 36 ⟨1329,[cash p,reserve,arg (input p) 4,shares,0,1845,shares],m⟩ := by
  let st := [reserve,arg (input p) 4,shares,0,1845,shares]
  let u := next p 20 ⟨1840,st,m⟩ p.journal
  let v := next u 5 ⟨1841,cash p::st,m⟩ p.journal
  have pre := Paths.removeCash (input p) (environment p) (localState p) shares m room
  rw [List.drop_zero,read] at pre
  have a : Advances p 20 ⟨1840,st,m⟩ := plain img cpu pre
  have b : Advances u 5 ⟨1841,cash p::st,m⟩ :=
    balance (pc:=1840) (xs:=st) img rfl (by decide +kernel) (by simp [st])
  have c := Paths.removePrice (input v) (environment v) (localState v)
    (cash p) reserve (arg (input p) 4) shares 0 1845 shares m
  exact a.trans (b.trans (plain (p:=v) img rfl c))

private theorem calculate (img : image p = code)
    (pre : Advances p gas ⟨1329,[x,y,n,d,bonus,ret,shares],m⟩)
    (target : ret ∈ EVM.jumpdests code) (wx : x < modulus) (wy : y < modulus)
    (wn : n < modulus) (wd : d < modulus) (extra : bonus < modulus) :
    let result := spec x y n d bonus
    Advances p (gas+fee 63 result) (landing 63 ret m [shares] x y n d bonus result) := by
  let t := next p gas ⟨1329,[x,y,n,d,bonus,ret,shares],m⟩ p.journal
  have path := Exchange.Proportion.run proportionChecked target (input t) m [shares]
    (by simp) x y n d bonus wx wy wn wd extra
  rw [← show image t = code from img] at path
  exact pre.trans (Gate.Linear.pure (p:=t) path)

theorem quoteAdd (img : image p = code) (cpu : p.cpu = ⟨1620,[shares],m⟩)
    (room : 32 ≤ m.length) (word : cash p < modulus) (valid : p.env.value ≤ cash p)
    (read : EVM.read 32 m = reserve) (fits : shares < modulus) :
    let eth := cash p-p.env.value
    let result := addLiquidity reserve shares p.env.value eth
    Advances p (60+fee 63 result)
      (landing 63 1643 m [shares] reserve shares p.env.value eth 1 result) := by
  have reserveFits : reserve < modulus := read ▸ EVM.read_lt 32 m
  exact calculate img (addArgs img cpu room word valid read)
    (by rw [destinations]; decide) reserveFits fits (Nat.lt_of_le_of_lt valid word)
    (Nat.lt_of_le_of_lt (Nat.sub_le ..) word) (by decide)

theorem quoteRemove (img : image p = code) (cpu : p.cpu = ⟨1829,[shares],m⟩)
    (room : 32 ≤ m.length) (word : cash p < modulus) (read : EVM.read 32 m = reserve)
    (fits : shares < modulus) :
    let n := arg (input p) 4
    let result := removeLiquidity (cash p) reserve n shares
    Advances p (36+fee 63 result)
      (landing 63 1845 m [shares] (cash p) reserve n shares 0 result) := by
  have reserveFits : reserve < modulus := read ▸ EVM.read_lt 32 m
  exact calculate img (removeArgs img cpu room read)
    (by rw [destinations]; decide) word reserveFits (EVM.read_lt 32 _) fits (by decide)

end FormalEVM.Market.Liquidity
