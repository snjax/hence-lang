import FormalEVM.Liquidity.Operation

namespace FormalEVM.Liquidity.Commit.Operation
open World DSL.Examples.Liquidity
set_option maxRecDepth 16000
set_option maxHeartbeats 550000

private def seedEvent : DSL.Event := ⟨"Seed",[.address,.uint,.uint],[true,false,false]⟩
private def provideEvent : DSL.Event :=
  ⟨"Provided",[.address,.uint,.uint,.uint],[true,false,false,false]⟩
private def removeEvent : DSL.Event :=
  ⟨"Removed",[.address,.uint,.uint,.uint],[true,false,false,false]⟩
private def swapEvent : DSL.Event :=
  ⟨"Swap",[.address,.address,.uint,.uint],[true,true,false,false]⟩

private theorem seedEncode (self lp a b : Nat) :
    V1.seedLog self lp a b = encode self seedEvent [lp,a,b] := by
  simp [encode,seedEvent,V1.seedLog,V1.seedTopic]
  rfl

private theorem provideEncode (self lp t a b : Nat) :
    provideLog self lp t a b = encode self provideEvent [lp,t,a,b] := by
  simp [encode,provideEvent,provideLog,provideTopic,List.append_assoc]
  rfl

private theorem removeEncode (self lp t a b : Nat) :
    removeLog self lp t a b = encode self removeEvent [lp,t,a,b] := by
  simp [encode,removeEvent,removeLog,removeTopic,List.append_assoc]
  rfl

private theorem swapEncode (self lp asset a b : Nat) :
    V1.swapLog self lp asset a b = encode self swapEvent [lp,asset,a,b] := by
  simp [encode,swapEvent,V1.swapLog,V1.swapTopic]
  rfl

theorem emits {o : Operation} {s : DSL.State} {f : Frame} (ok : o.Valid s f) :
    Emits f.owner.val (o.log s f.sender.val) (o.event s f.owner.val f.sender.val) := by
  have user := f.sender.isLt
  cases o with
  | seed a b =>
    obtain ⟨_,_,ha,hb⟩ := ok
    refine ⟨seedEvent,by decide +kernel,rfl,rfl,rfl,?_,seedEncode ..⟩
    simp [seedEvent,log,DSL.Ty.fits,user]
    omega
  | provide t =>
    obtain ⟨_,left,right,limit,_⟩ := ok
    unfold EVM.modulus at limit
    refine ⟨provideEvent,by decide +kernel,rfl,rfl,rfl,?_,provideEncode ..⟩
    simp [provideEvent,log,DSL.Ty.fits,user]
    omega
  | remove t =>
    obtain ⟨_,hx,hy,a,b,word⟩ := ok
    unfold EVM.modulus at word
    have left := payout_le (Nat.le_trans a b) (X s)
    have right := payout_le (Nat.le_trans a b) (Y s)
    refine ⟨removeEvent,by decide +kernel,rfl,rfl,rfl,?_,removeEncode ..⟩
    simp [removeEvent,log,DSL.Ty.fits,user]
    omega
  | trade d buy dx dy =>
    obtain ⟨hx,le,hy⟩ := ok
    have token : d.inAsset < 2^160 := by cases d <;> decide
    refine ⟨swapEvent,by decide +kernel,rfl,rfl,rfl,?_,swapEncode ..⟩
    simp [swapEvent,log,DSL.Ty.fits,user,token]
    omega

end FormalEVM.Liquidity.Commit.Operation
