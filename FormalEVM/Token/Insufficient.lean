import FormalEVM.Token.Table
import FormalEVM.Proof.Blocks

namespace FormalEVM.Token
open EVM
set_option maxRecDepth 12000
set_option maxHeartbeats 600000

variable (i : Input) (e : Storage.Env) (s : Storage.State)

private theorem insufficient (id who available k n src dst x : Nat) :
    ∃ last, Storage.Plain code i e
      ⟨120,[id,available,k,n,src,dst],write 32 x ++ write 32 who⟩ s 32 last s ∧
      Storage.step code i e last s = .halt 0 true
        (write 4 id ++ write 32 who ++ write 32 available ++ write 32 n) := by
  let m := write 32 x ++ write 32 who
  let m₁ := write 32 id ++ write 32 who
  let m₂ := m₁ ++ write 32 available
  let m₃ := m₂ ++ write 32 n
  refine ⟨⟨134,[28,100,src,dst],m₃⟩,?_,Storage.step_halt ?_⟩
  · refine Storage.first (g := 1) (b := ⟨121,[id,available,k,n,src,dst],m⟩) (t := s) rfl (by simp) ?_
    refine Storage.first (g := 2) (b := ⟨122,[0,id,available,k,n,src,dst],m⟩) (t := s) rfl (by simp) ?_
    refine Storage.first (g := 3) (b := ⟨123,[available,k,n,src,dst],m₁⟩) (t := s)
      (Storage.mstore (n := 64) rfl rfl (by decide +kernel) rfl) (by simp) ?_
    refine Storage.first (g := 3) (b := ⟨125,[64,available,k,n,src,dst],m₁⟩) (t := s) rfl (by simp) ?_
    refine Storage.first (g := 6) (b := ⟨126,[k,n,src,dst],m₂⟩) (t := s)
      (Storage.mstore (n := 64) rfl rfl (by decide +kernel) rfl) (by simp) ?_
    refine Storage.first (g := 2) (b := ⟨127,[n,src,dst],m₂⟩) (t := s) rfl (by simp) ?_
    refine Storage.first (g := 3) (b := ⟨129,[96,n,src,dst],m₂⟩) (t := s) rfl (by simp) ?_
    refine Storage.first (g := 6) (b := ⟨130,[src,dst],m₃⟩) (t := s)
      (Storage.mstore (n := 96) rfl rfl (by decide +kernel) rfl) (by simp) ?_
    refine Storage.first (g := 3) (b := ⟨132,[100,src,dst],m₃⟩) (t := s) rfl (by simp) ?_
    exact Storage.first (g := 3) (b := ⟨134,[28,100,src,dst],m₃⟩) (t := s) rfl (by simp) (.refl _ _)
  · change Action.halt (expand m₃ 28 100) true (slice m₃ 28 100) = _
    rw [expand,show m₃.length = 128 by rfl]
    rfl

theorem lowBalancePath (available k n src dst x y : Nat) :
    ∃ last, Storage.Plain code i e
      ⟨110,[available,k,n,src,dst],write 32 x ++ write 32 y⟩ s 45 last s ∧
      Storage.step code i e last s = .halt 0 true
        (write 4 (methodID "ERC20InsufficientBalance(address,uint256,uint256)") ++
          write 32 src ++ write 32 available ++ write 32 n) := by
  let m := write 32 x ++ write 32 y
  let m' := write 32 x ++ write 32 src
  let id := read 4 (code.drop 116)
  rw [show methodID "ERC20InsufficientBalance(address,uint256,uint256)" = id by decide +kernel]
  obtain ⟨last,tail,halt⟩ := insufficient i e s id src available k n src dst x
  refine ⟨last,Storage.join (g := 13) ?_ tail,halt⟩
  refine Storage.first (g := 1) (b := ⟨111,[available,k,n,src,dst],m⟩) (t := s) rfl (by simp) ?_
  refine Storage.first (g := 3) (b := ⟨112,[src,available,k,n,src,dst],m⟩) (t := s) rfl (by simp) ?_
  refine Storage.first (g := 3) (b := ⟨114,[32,src,available,k,n,src,dst],m⟩) (t := s) rfl (by simp) ?_
  refine Storage.first (g := 3) (b := ⟨115,[available,k,n,src,dst],m'⟩) (t := s)
    (Storage.mstore (n := 64) rfl rfl (by decide +kernel) rfl) (by simp) ?_
  exact Storage.first (g := 3) (b := ⟨120,[id,available,k,n,src,dst],m'⟩) (t := s) rfl (by simp) (.refl _ _)

theorem lowAllowancePath (available k n src dst x y : Nat) :
    ∃ last, Storage.Plain code i e
      ⟨97,[available,k,n,src,dst],write 32 x ++ write 32 y⟩ s 55 last s ∧
      Storage.step code i e last s = .halt 0 true
        (write 4 (methodID "ERC20InsufficientAllowance(address,uint256,uint256)") ++
          write 32 e.caller ++ write 32 available ++ write 32 n) := by
  let m := write 32 x ++ write 32 y
  let m' := write 32 x ++ write 32 e.caller
  let id := read 4 (code.drop 103)
  rw [show methodID "ERC20InsufficientAllowance(address,uint256,uint256)" = id by decide +kernel]
  obtain ⟨last,tail,halt⟩ := insufficient i e s id e.caller available k n src dst x
  refine ⟨last,Storage.join (g := 23) ?_ tail,halt⟩
  refine Storage.first (g := 1) (b := ⟨98,[available,k,n,src,dst],m⟩) (t := s) rfl (by simp) ?_
  refine Storage.first (g := 2) (b := ⟨99,[e.caller,available,k,n,src,dst],m⟩) (t := s) rfl (by simp) ?_
  refine Storage.first (g := 3) (b := ⟨101,[32,e.caller,available,k,n,src,dst],m⟩) (t := s) rfl (by simp) ?_
  refine Storage.first (g := 3) (b := ⟨102,[available,k,n,src,dst],m'⟩) (t := s)
    (Storage.mstore (n := 64) rfl rfl (by decide +kernel) rfl) (by simp) ?_
  refine Storage.first (g := 3) (b := ⟨107,[id,available,k,n,src,dst],m'⟩) (t := s) rfl (by simp) ?_
  refine Storage.first (g := 3) (b := ⟨109,[120,id,available,k,n,src,dst],m'⟩) (t := s) rfl (by simp) ?_
  exact Storage.one (Storage.jump rfl (by rw [destinations]; decide)) (by simp)

end FormalEVM.Token
