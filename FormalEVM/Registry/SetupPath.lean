import FormalEVM.Registry.Launch
import FormalEVM.Market.Local

/-! Exact cold setup, with the same dispatcher and SSTORE guards as Market. -/
namespace FormalEVM.Registry.Setup
open EVM IR Market
open Exchange (factorySlot configured)
set_option maxRecDepth 64000
set_option maxHeartbeats 1200000

def payload (asset : World.Address) := write 4 0x66d38203 ++ write 32 asset.val
def input (asset : World.Address) : Input := ⟨payload asset,0⟩

theorem arg (asset : World.Address) : read 32 ((input asset).data.drop 4) = asset.val := by
  rw [show (input asset).data.drop 4 = write 32 asset.val from rfl,read_write,
    Nat.mod_eq_of_lt (Nat.lt_trans asset.isLt (by decide))]

theorem tag (asset : World.Address) : Region.sig (input asset) = 0x66d38203 := by
  change read 4 (write 4 0x66d38203 ++ write 32 asset.val) = _
  rw [Proof.Inline.read_prefix,read_write]

theorem decodes (asset : World.Address) : Exchange.Decodes .setup (input asset) := by
  refine ⟨(tag asset).trans setupSelector.symm,⟨rfl,?_⟩,(Exchange.wellTyped _ _).mpr ?_⟩
  · change 36 ≤ (payload asset).length
    simp [payload]
  · change read 32 ((input asset).data.drop 4) >>> 160 = 0
    rw [arg,Nat.shiftRight_eq_div_pow,Nat.div_eq_zero_iff_lt (by decide)]
    exact asset.isLt

variable {asset : World.Address} {e : Storage.Env} {s : Storage.State}

theorem first (asset : World.Address) (e : Storage.Env) (s : Storage.State)
    (cold : s.warm 0 = false) :
    Storage.Plain code (input asset) e origin s 2224 ⟨954,[s.current 0,asset.val],[]⟩ (s.touch 0) := by
  have ok := decodes asset
  have p := guarded (m:=.setup) (tagHit ok) e s
  rw [ite_eq_left ok.2.1] at p
  have price : Bucket.cost Market.plan (input asset) + Bucket.gateCost (StaticABI.size (Exchange.method .setup)) = 94 := by
    unfold Bucket.cost Bucket.groupCost
    rw [tag]
    decide +kernel
  rw [price,show body .setup = 942 by decide +kernel] at p
  have clean := Paths.asset (input asset) e s
  rw [arg,Nat.shiftRight_eq_div_pow,ite_eq_left (Nat.div_eq_zero_iff_lt (by decide : 0 < 2^160) |>.mpr asset.isLt)] at clean
  have load := Storage.loadStep (i:=input asset) (e:=e) (code:=code) (pc:=953) (mem:=[])
    (key:=0) (s:=s) (stk:=[asset.val]) (by decide +kernel) (by simp)
  rw [cold] at load
  exact Storage.join (Storage.join (Storage.join p clean) (Paths.getAsset _ _ _ _)) load

theorem firstWrite (e : Storage.Env) (s : Storage.State) (k v pc : Nat)
    (slot : s.current k = 0) (original : e.original k = 0) (warm : s.warm k = true)
    (nonzero : v ≠ 0) (rw : e.static = false) (op : (code[pc]?.getD 0).toNat = 0x55) :
    Storage.Plain code (input asset) e ⟨pc,[k,v],[]⟩ s 20000
      ⟨pc+1,[],[]⟩ (s.store e k v) := by
  have q := Storage.writeStep (i:=input asset) (e:=e) (mem:=[]) (key:=k) (value:=v) (s:=s)
    (stk:=[]) op rw (by simp)
  have price : Storage.writePrice s e k v = 20000 := by
    simp [Storage.writePrice,Storage.sstoreCost,warm,slot,original,nonzero]
  rw [price] at q
  exact q

theorem writes (nonzero : asset.val ≠ 0) (who : e.caller ≠ 0)
    (fresh : s.current = fun _ => 0) (cold : s.warm = fun _ => false)
    (original : e.original = fun _ => 0) (rw : e.static = false) :
    Storage.Plain code (input asset) e origin s 44381
      ⟨978,[],[]⟩ (configured s e asset.val) := by
  have p := Storage.join (first asset e s (by rw [cold])) (Paths.unused _ _ _ _ _)
  rw [fresh,ite_eq_left (by simp [flag,nonzero])] at p
  have read := Storage.loadStep (i:=input asset) (e:=e) (code:=code) (pc:=965) (mem:=[])
    (key:=factorySlot) (s:=s.touch 0) (stk:=[asset.val]) (by decide +kernel) (by simp)
  rw [show (s.touch 0).warm factorySlot = false by
      simp [Storage.State.touch,cold,show factorySlot ≠ 0 by decide],show (s.touch 0).current factorySlot = 0 by
      change s.current _ = _; rw [fresh]] at read
  have t := Storage.join (Storage.join p (Paths.getCreator _ _ _ _)) read
  have q := Storage.join (Storage.join t (Paths.fresh _ _ _ _ _)) (Paths.assetUpdate _ _ _ _)
  have u := firstWrite (asset:=asset) e ((s.touch 0).touch factorySlot) 0 asset.val 970
    (by change s.current 0 = _;rw [fresh]) (by rw [original]) (by rfl') nonzero rw (by decide +kernel)
  have w := firstWrite (asset:=asset) e (((s.touch 0).touch factorySlot).store e 0 asset.val)
    factorySlot e.caller 977 (by
      rw [Storage.State.store_other _ _ (by decide)]
      change s.current _ = _
      rw [fresh]) (by rw [original]) (by rfl') who rw (by decide +kernel)
  exact Storage.join (Storage.join (Storage.join q u) (Paths.creatorUpdate _ _ _)) w

theorem repeatPath (present : s.current 0 ≠ 0) (cold : s.warm 0 = false) :
    Storage.Plain code (input asset) e origin s 2251
      ⟨66,[0,0,asset.val],[]⟩ (s.touch 0) := by
  have p := Storage.join (first asset e s cold) (Paths.unused _ _ _ _ _)
  rw [ite_eq_right (by simp [Nat.or_eq_zero_iff,present])] at p
  have q : Path code (input asset) ⟨63,[asset.val],[]⟩ 5 ⟨66,[0,0,asset.val],[]⟩ := by
    refine Path.first (g:=1) (b:=⟨64,[asset.val],[]⟩) (by rfl') (by simp) ?_
    refine Path.first (g:=2) (b:=⟨65,[0,asset.val],[]⟩) (by rfl') (by simp) ?_
    exact Path.first (g:=2) (by rfl') (by simp) (.refl _)
  exact Storage.join p (Storage.Path.ofPure q)

end FormalEVM.Registry.Setup
