import FormalEVM.Proof.Account.Proxy.Code
import FormalEVM.World.Gate

/- The owner gate precedes selector decoding, including the administrative branch.
   The implementation acquires the same transient slot on external calls. -/
namespace FormalEVM.Proof.Account.Proxy
open Steps EVM
set_option maxRecDepth 9000
set_option maxHeartbeats 900000

namespace Config
variable (d : Config)

def gatedFailure : Nat := if d.wide then 124 else 84

def gatedRuntime : Bytes :=
  [95,92,96,84,87] ++
  [95,53,96,224,28,99,213,94,198,151,20,96,88,87,54,95,95,55,96,UInt8.ofNat d.width,95,54,95,95,25,84,115] ++
  EVM.write 20 d.delta ++ [2,115] ++ EVM.write 20 d.first.val ++
  [1,90,244,21,96,UInt8.ofNat d.gatedFailure,87,61,95,243,91,95,95,253,91,51,115] ++
  EVM.write 20 d.admin.val ++ [20,21,52,23,96,84,87,96,1,95,25,85,0] ++
  if d.wide then [91,61,95,253] else []

theorem gatedJumps : EVM.jumpdests d.gatedRuntime =
    (if d.wide then [124,88,84] else [88,84]) := by
  rcases d with ⟨_,_,_,w⟩
  cases w <;> rfl

theorem gate : World.Execution.Gate.Installed d.gatedRuntime 84 :=
  ⟨⟨rfl,rfl,rfl,rfl,rfl,by rw [d.gatedJumps]; split <;> decide⟩,⟨rfl,rfl,rfl,rfl⟩⟩

theorem gatedWidth : EVM.read 1 (d.gatedRuntime.drop 24) = d.width := by
  rcases d with ⟨_,_,_,w⟩
  cases w <;> rfl

theorem gatedTail : EVM.read 1 (d.gatedRuntime.drop 79) = d.gatedFailure := by
  rcases d with ⟨_,_,_,w⟩
  cases w <;> rfl

private theorem gatedAppend (n : Nat) (x : Nat) (tail : Bytes) :
    EVM.read n (EVM.write n x ++ tail) = EVM.read n (EVM.write n x) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [EVM.write,EVM.read,List.cons_append,List.headD_cons,List.tail_cons,ih]

theorem gatedDelta : EVM.read 20 (d.gatedRuntime.drop 32) = d.delta := by
  have he : d.gatedRuntime.drop 32 = EVM.write 20 d.delta ++ d.gatedRuntime.drop 52 := by rfl
  rw [he,gatedAppend,EVM.read_write]
  exact Nat.mod_eq_of_lt (show d.delta < 256^20 from Nat.mod_lt _ (by decide))

theorem gatedFirst : EVM.read 20 (d.gatedRuntime.drop 54) = d.first.val := by
  have he : d.gatedRuntime.drop 54 = EVM.write 20 d.first.val ++ d.gatedRuntime.drop 74 := by rfl
  rw [he,gatedAppend,EVM.read_write]
  exact Nat.mod_eq_of_lt d.first.isLt

theorem gatedAdmin : EVM.read 20 (d.gatedRuntime.drop 91) = d.admin.val := by
  have he : d.gatedRuntime.drop 91 = EVM.write 20 d.admin.val ++ d.gatedRuntime.drop 111 := by rfl
  rw [he,gatedAppend,EVM.read_write]
  exact Nat.mod_eq_of_lt d.admin.isLt

end Config

private theorem raw (xs : Bytes) : read 4 (213::94::198::151::xs) = Proxy.selector := by
  simp only [EVM.read,List.headD_cons,List.tail_cons]
  decide +kernel

private theorem route (d : Config) (i : Input) :
    Path d.gatedRuntime i ⟨5,[],[]⟩ 20 ⟨18,[88,flag (Proxy.selector = read 4 i.data)],[]⟩ := by
  refine Path.first (g := 2) (b := ⟨6,[0],[]⟩) rfl (by simp) ?_
  refine Path.first (g := 3) (b := ⟨7,[read 32 i.data],[]⟩) rfl (by simp) ?_
  refine Path.first (g := 3) (b := ⟨9,[224,read 32 i.data],[]⟩) rfl (by simp) ?_
  refine Path.first (g := 3) (b := ⟨10,[read 4 i.data],[]⟩)
    (by rw [← EVM.selector]; rfl) (by simp) ?_
  have he : read 4 (d.gatedRuntime.drop 11) = Proxy.selector := raw (d.gatedRuntime.drop 15)
  refine Path.first (g := 3) (b := ⟨15,[Proxy.selector,read 4 i.data],[]⟩) (push4 rfl he) (by simp) ?_
  refine Path.first (g := 3) (b := ⟨16,[flag (Proxy.selector = read 4 i.data)],[]⟩)
    rfl (by simp) ?_
  exact Path.first (g := 3) (push1 rfl rfl) (by simp) (.refl _)

theorem gatedOrdinary (d : Config) (i : Input) (ordinary : read 4 i.data ≠ Proxy.selector) :
    Path d.gatedRuntime i ⟨5,[],[]⟩ 30 ⟨19,[],[]⟩ := by
  have p := route d i
  rw [flag,ite_eq_right (Ne.symm ordinary)] at p
  exact p.trans (extra := 10) (.first (g := 10) (conditional rfl (by rw [d.gatedJumps]; split <;> decide)) (by simp) (.refl _))

theorem gatedAdmin (d : Config) (i : Input) (hit : read 4 i.data = Proxy.selector) :
    Path d.gatedRuntime i ⟨5,[],[]⟩ 30 ⟨88,[],[]⟩ := by
  have p := route d i
  rw [flag,ite_eq_left hit.symm] at p
  exact p.trans (extra := 10) (.first (g := 10) (conditional rfl (by rw [d.gatedJumps]; split <;> decide)) (by simp) (.refl _))

end FormalEVM.Proof.Account.Proxy

