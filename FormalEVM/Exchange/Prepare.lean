import FormalEVM.Exchange.Query
import FormalEVM.World.ExactPath
import FormalEVM.World.BalanceCall

namespace FormalEVM.Exchange
open World World.Execution
open DSL.Exchange (Direction Exact)
set_option maxRecDepth 24000
set_option maxHeartbeats 1500000

def queryFrame (self : Address) (n r : Nat) : EVM.Frame :=
  ⟨928,[self.val,n,r],headWord⟩

def gasFrame (self : Address) (target n r : Nat) : EVM.Frame :=
  ⟨939,[target,0,36,0,32,n,r],Balance.query self⟩

private theorem encode (i : EVM.Input) (e : EVM.Storage.Env) (s : EVM.Storage.State)
    (self : Address) (n r : Nat) :
    EVM.Storage.Plain code i e (queryFrame self n r) s 21
      ⟨938,[0,0,36,0,32,n,r],Balance.query self⟩ s := by
  let m := Balance.query self
  refine EVM.Storage.first (g := 3) (b := ⟨930,[4,self.val,n,r],headWord⟩) (t := s)
    rfl (by simp) ?_
  refine EVM.Storage.first (g := 6) (b := ⟨931,[n,r],m⟩) (t := s)
    (EVM.Storage.mstore (n := 32) rfl (by simp [headWord]) (by decide) ?_) (by simp) ?_
  · simp only [EVM.put,EVM.write_length]
    have h : (EVM.write 32 self.val).isEmpty = false := rfl
    rw [h]
    change EVM.write 4 0x70a08231 ++ EVM.write 32 self.val ++ [] = _
    rw [List.append_nil]
    rfl
  refine EVM.Storage.first (g := 3) (b := ⟨933,[32,n,r],m⟩) (t := s) rfl (by simp) ?_
  refine EVM.Storage.first (g := 2) (b := ⟨934,[0,32,n,r],m⟩) (t := s) rfl (by simp) ?_
  refine EVM.Storage.first (g := 3) (b := ⟨936,[36,0,32,n,r],m⟩) (t := s) rfl (by simp) ?_
  refine EVM.Storage.first (g := 2) (b := ⟨937,[0,36,0,32,n,r],m⟩) (t := s) rfl (by simp) ?_
  refine EVM.Storage.first (g := 2) (b := ⟨938,[0,0,36,0,32,n,r],m⟩) (t := s) rfl (by simp) ?_
  exact .refl _ _

def reserveFee (s : EVM.Storage.State) := 21 + EVM.Storage.sloadCost (s.warm 0)

theorem encodeAndLoad (i : EVM.Input) (e : EVM.Storage.Env) (s : EVM.Storage.State)
    (self : Address) (n r : Nat) :
    EVM.Storage.Plain code i e (queryFrame self n r) s (reserveFee s)
      (gasFrame self (s.current 0) n r) (s.touch 0) :=
  EVM.Storage.join (encode i e s self n r) (IR.Region.load rfl (by simp))

end FormalEVM.Exchange
