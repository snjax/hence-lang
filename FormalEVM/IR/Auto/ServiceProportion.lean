import FormalEVM.IR.Auto.ServiceReserve
import FormalEVM.Exchange.Proportion
import FormalEVM.DSL.Exchange.Liquidity.Spec

/-! Reuse one checked proportion kernel for the two LP methods. The
    generator can choose the code layout and instruction sequence. It must
    reach the exact argument stack and return to the settlement entry. -/
namespace FormalEVM.IR.Auto.ServiceProportion
open EVM World.Execution Exchange.Proportion
open DSL.Exchange.Full.Liquidity (proportion)

def quoted (code : Bytes) (d : Snapshot) (start : EVM.Frame) (gas bad ret : Nat)
    (m : Bytes) (shares x y n den bonus : Nat) : Prop :=
  let result := proportion x y n den bonus
  ReadPath code d start (gas + fee bad result)
    (landing bad ret m [shares] x y n den bonus result)

theorem execute {code : Bytes} {d : Snapshot} {start : EVM.Frame} {gas bad ret pc : Nat}
    {m : Bytes} {shares x y n den bonus : Nat}
    (path : ReadPath code d start gas ⟨pc,[x,y,n,den,bonus,ret,shares],m⟩)
    (kernel : check code pc bad = true) (to : ret ∈ jumpdests code)
    (wx : x < modulus) (wy : y < modulus) (wn : n < modulus)
    (wd : den < modulus) (inc : bonus < modulus) :
    quoted code d start gas bad ret m shares x y n den bonus :=
  path.trans (ReadPath.pure (Exchange.Proportion.run kernel to d.input m [shares]
    (by simp) x y n den bonus wx wy wn wd inc))

structure Certificate (code : Bytes) (queryAt bad : Nat)
    (deposit withdraw : ServiceReserve.Site) (issued removed : Nat) : Prop where
  addQuery : ServiceReserve.Checked code queryAt bad deposit
  removeQuery : ServiceReserve.Checked code queryAt bad withdraw
  add : ∀ (d : Snapshot) (m : Bytes) (shares : Nat),
    32 ≤ m.length → d.balance < modulus → shares < modulus → d.input.value ≤ d.balance →
    quoted code d ⟨deposit.reserve,[shares],m⟩ 60 bad issued m shares
      (read 32 m) shares d.input.value (d.balance - d.input.value) 1
  remove : ∀ (d : Snapshot) (m : Bytes) (shares : Nat),
    32 ≤ m.length → d.balance < modulus → shares < modulus →
    quoted code d ⟨withdraw.reserve,[shares],m⟩ 36 bad removed m shares
      d.balance (read 32 m) (read 32 (d.input.data.drop 4)) shares 0

end FormalEVM.IR.Auto.ServiceProportion
