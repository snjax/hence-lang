import FormalEVM.Market.Liquidity.ExactWrite
import FormalEVM.Market.Liquidity.Math

/-! Both ratio decisions over mathematical numbers with word bounds on
    intermediate products. The rejection also includes its final REVERT. -/
namespace FormalEVM.Market.Liquidity
open World World.Execution
open FormalEVM.Token (arg)
open EVM (modulus)
open DSL.LP (supply)
open DSL.Exchange.Full.Liquidity (proportion)
open Exchange.Proportion (fee landing addLiquidity removeLiquidity)
set_option maxHeartbeats 500000
set_option maxRecDepth 48000

variable {o : Origin} {p : Process} {m : Bytes} {asset : Address} {reserve : Nat}

def depositResult (j : State) (s : DSL.State) (p : Process) (asset : Address)
    (m : Bytes) (reserve : Nat) :=
  match proportion reserve (supply s) p.env.value (cash p-p.env.value) 1 with
  | none => Gate.rejected j p (60+fee 63 none+5)
  | some (tokens,minted) =>
    let cost := 60+fee 63 (some (tokens,minted))
    let q := next p cost ⟨1643,[tokens,minted,supply s],m⟩ p.journal
    Exact.low j p cost (moreResult j s q asset m tokens minted)

def withdrawChoice (j : State) (s : DSL.State) (p : Process) (asset : Address)
    (m : Bytes) (r : Option (Nat × Nat)) :=
  match r with
  | none => Gate.rejected j p (36+fee 63 none+5)
  | some (eth,tokens) =>
    let cost := 36+fee 63 (some (eth,tokens))
    let q := next p cost ⟨1845,[eth,tokens,supply s],m⟩ p.journal
    Exact.low j p cost (burnResult j s q asset m eth tokens)

def withdrawResult (j : State) (s : DSL.State) (p : Process) (asset : Address)
    (m : Bytes) (reserve : Nat) :=
  withdrawChoice j s p asset m (proportion (cash p) reserve (arg (input p) 4) (supply s) 0)

theorem depositExact (h : Live o p o.source)
    (cpu : p.cpu = ⟨1620,[supply o.source],m⟩) (mem : m.length = 64)
    (word : cash p < modulus) (paid : p.env.value ≤ cash p)
    (read : EVM.read 32 m = reserve) (coin : DSL.Exchange.token o.source = asset.val) :
    eval o.entry p = depositResult o.entry o.source p asset m reserve := by
  have path := quoteAdd h.img cpu (by omega) word paid read h.valid.lp.fits
  dsimp only at path
  unfold depositResult
  cases res : proportion reserve (supply o.source) p.env.value (cash p-p.env.value) 1 with
  | none =>
    have eq : addLiquidity reserve (supply o.source) p.env.value (cash p-p.env.value) = none := res
    rw [eq,landing] at path
    exact path.declined h.img (by change 4 ≤ 1022; decide) o.entry
  | some pair =>
    obtain ⟨tokens,minted⟩ := pair
    have eq : addLiquidity reserve (supply o.source) p.env.value (cash p-p.env.value) =
        some (tokens,minted) := res
    rw [eq,landing] at path
    apply Exact.adv path
    exact moreExact (tokens:=tokens) (minted:=minted) (m:=m) (h.step _ _) rfl
      mem (bounds res).1 (bounds res).2 coin

private theorem withdrawChoice_exact (h : Live o p o.source) (mem : m.length = 64)
    (coin : DSL.Exchange.token o.source = asset.val) {r : Option (Nat × Nat)}
    (res : proportion (cash p) reserve (arg (input p) 4) (supply o.source) 0 = r)
    (path : Advances p (36+fee 63 r)
      (landing 63 1845 m [supply o.source] (cash p) reserve (arg (input p) 4) (supply o.source) 0 r)) :
    eval o.entry p = withdrawChoice o.entry o.source p asset m r := by
  cases r with
  | none => exact path.declined h.img (by change 4 ≤ 1022;decide) o.entry
  | some pair =>
    obtain ⟨eth,tokens⟩ := pair
    rw [landing] at path
    apply Exact.adv path
    exact burnExact (tokens:=tokens) (eth:=eth) (m:=m) (h.step _ _) rfl mem (bounds res).2 coin

theorem withdrawExact (h : Live o p o.source)
    (cpu : p.cpu = ⟨1829,[supply o.source],m⟩) (mem : m.length = 64)
    (word : cash p < modulus) (read : EVM.read 32 m = reserve)
    (coin : DSL.Exchange.token o.source = asset.val) :
    eval o.entry p = withdrawResult o.entry o.source p asset m reserve :=
  withdrawChoice_exact (reserve:=reserve) h mem coin rfl
    (quoteRemove h.img cpu (by omega) word read h.valid.lp.fits)

end FormalEVM.Market.Liquidity
