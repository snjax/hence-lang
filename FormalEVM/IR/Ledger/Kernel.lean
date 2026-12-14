-- Rebuild with python3 backend/ledger_kernel.py
import FormalEVM.LP.Fragment

namespace FormalEVM.IR.Ledger
open EVM
set_option maxRecDepth 24000
set_option maxHeartbeats 500000

def kernel : Bytes := [95, 53, 96, 224, 28, 97, 1, 57, 86, 91, 95, 95, 253, 91, 95, 82, 96, 32, 95, 243, 91, 96, 1, 84, 96, 13, 86, 91, 96, 4, 53, 128, 96, 160, 28, 96, 9, 87, 96, 2, 1, 84, 96, 13, 86, 91, 96, 4, 53, 96, 36, 53, 129, 23, 96, 160, 28, 96, 9, 87, 95, 82, 96, 36, 53, 96, 32, 82, 96, 64, 95, 32, 96, 1, 96, 161, 27, 23, 84, 96, 13, 86, 91, 96, 4, 53, 128, 96, 160, 28, 96, 9, 87, 51, 128, 95, 82, 129, 96, 32, 82, 96, 36, 53, 128, 96, 64, 95, 32, 96, 1, 96, 161, 27, 23, 85, 95, 82, 127, 140, 91, 225, 229, 235, 236, 125, 91, 209, 79, 113, 66, 125, 30, 132, 243, 221, 3, 20, 192, 247, 178, 41, 30, 91, 32, 10, 200, 199, 195, 185, 37, 97, 1, 10, 86, 91, 96, 1, 96, 36, 53, 96, 4, 53, 129, 129, 23, 96, 160, 28, 96, 9, 87, 96, 68, 53, 96, 195, 86, 91, 95, 96, 4, 53, 128, 96, 160, 28, 96, 9, 87, 51, 96, 36, 53, 91, 129, 96, 2, 1, 128, 84, 130, 129, 16, 96, 9, 87, 130, 144, 3, 144, 85, 130, 96, 2, 1, 128, 84, 130, 1, 144, 85, 146, 97, 1, 23, 87, 91, 145, 95, 82, 144, 127, 221, 242, 82, 173, 27, 226, 200, 155, 105, 194, 176, 104, 252, 55, 141, 170, 149, 43, 167, 241, 99, 196, 161, 22, 40, 245, 90, 77, 245, 35, 179, 239, 91, 96, 32, 95, 163, 96, 1, 95, 82, 96, 32, 95, 243, 91, 128, 95, 82, 51, 96, 32, 82, 96, 64, 95, 32, 96, 1, 96, 161, 27, 23, 128, 84, 132, 129, 16, 96, 9, 87, 132, 144, 3, 144, 85, 96, 228, 86, 91]
def image (client : Bytes) : Bytes := 95 :: 53 :: 96 :: 224 :: 28 :: 97 :: 1 :: 57 :: 86 :: 91 :: 95 :: 95 :: 253 :: 91 :: 95 :: 82 :: 96 :: 32 :: 95 :: 243 :: 91 :: 96 :: 1 :: 84 :: 96 :: 13 :: 86 :: 91 :: 96 :: 4 :: 53 :: 128 :: 96 :: 160 :: 28 :: 96 :: 9 :: 87 :: 96 :: 2 :: 1 :: 84 :: 96 :: 13 :: 86 :: 91 :: 96 :: 4 :: 53 :: 96 :: 36 :: 53 :: 129 :: 23 :: 96 :: 160 :: 28 :: 96 :: 9 :: 87 :: 95 :: 82 :: 96 :: 36 :: 53 :: 96 :: 32 :: 82 :: 96 :: 64 :: 95 :: 32 :: 96 :: 1 :: 96 :: 161 :: 27 :: 23 :: 84 :: 96 :: 13 :: 86 :: 91 :: 96 :: 4 :: 53 :: 128 :: 96 :: 160 :: 28 :: 96 :: 9 :: 87 :: 51 :: 128 :: 95 :: 82 :: 129 :: 96 :: 32 :: 82 :: 96 :: 36 :: 53 :: 128 :: 96 :: 64 :: 95 :: 32 :: 96 :: 1 :: 96 :: 161 :: 27 :: 23 :: 85 :: 95 :: 82 :: 127 :: 140 :: 91 :: 225 :: 229 :: 235 :: 236 :: 125 :: 91 :: 209 :: 79 :: 113 :: 66 :: 125 :: 30 :: 132 :: 243 :: 221 :: 3 :: 20 :: 192 :: 247 :: 178 :: 41 :: 30 :: 91 :: 32 :: 10 :: 200 :: 199 :: 195 :: 185 :: 37 :: 97 :: 1 :: 10 :: 86 :: 91 :: 96 :: 1 :: 96 :: 36 :: 53 :: 96 :: 4 :: 53 :: 129 :: 129 :: 23 :: 96 :: 160 :: 28 :: 96 :: 9 :: 87 :: 96 :: 68 :: 53 :: 96 :: 195 :: 86 :: 91 :: 95 :: 96 :: 4 :: 53 :: 128 :: 96 :: 160 :: 28 :: 96 :: 9 :: 87 :: 51 :: 96 :: 36 :: 53 :: 91 :: 129 :: 96 :: 2 :: 1 :: 128 :: 84 :: 130 :: 129 :: 16 :: 96 :: 9 :: 87 :: 130 :: 144 :: 3 :: 144 :: 85 :: 130 :: 96 :: 2 :: 1 :: 128 :: 84 :: 130 :: 1 :: 144 :: 85 :: 146 :: 97 :: 1 :: 23 :: 87 :: 91 :: 145 :: 95 :: 82 :: 144 :: 127 :: 221 :: 242 :: 82 :: 173 :: 27 :: 226 :: 200 :: 155 :: 105 :: 194 :: 176 :: 104 :: 252 :: 55 :: 141 :: 170 :: 149 :: 43 :: 167 :: 241 :: 99 :: 196 :: 161 :: 22 :: 40 :: 245 :: 90 :: 77 :: 245 :: 35 :: 179 :: 239 :: 91 :: 96 :: 32 :: 95 :: 163 :: 96 :: 1 :: 95 :: 82 :: 96 :: 32 :: 95 :: 243 :: 91 :: 128 :: 95 :: 82 :: 51 :: 96 :: 32 :: 82 :: 96 :: 64 :: 95 :: 32 :: 96 :: 1 :: 96 :: 161 :: 27 :: 23 :: 128 :: 84 :: 132 :: 129 :: 16 :: 96 :: 9 :: 87 :: 132 :: 144 :: 3 :: 144 :: 85 :: 96 :: 228 :: 86 :: 91 :: client

/-- Appending code never invalidates a JUMPDEST already decoded in a prefix. -/
theorem extendDest {k : Nat} {c : Bytes} (client : Bytes)
    (old : k ∈ jumpdests c) : k ∈ jumpdests (c ++ client) := by
  simp only [jumpdests,List.foldl_append] at old ⊢
  generalize (List.foldl _ _ c) = start at old ⊢
  induction client generalizing start with
  | nil => exact old
  | cons x xs ih =>
    apply ih
    obtain ⟨p,n,ds⟩ := start
    simp only at old
    by_cases skip : n = 0 <;> by_cases isDest : x = 0x5b <;> simp [skip,isDest,old]

def tablePC := 314
def totalSupplyPC := 20
def balanceOfPC := 27
def allowancePC := 45
def approvePC := 82
def transferPC := 179
def transferFromPC := 155

variable (client : Bytes)
local notation "code" => image client

namespace Paths
theorem head (i : Input) (e : Storage.Env) (s : Storage.State) :
    Storage.Plain code i e ⟨0,[],[]⟩ s 22
      ⟨313,[((read 32 (i.data.drop 0)) >>> 224)],[]⟩ s := by
  refine Storage.first (g := 2) (b := ⟨1,[0],[]⟩) (t := s)
    rfl (by simp) ?_
  refine Storage.first (g := 3) (b := ⟨2,[(read 32 (i.data.drop 0))],[]⟩) (t := s)
    rfl (by simp) ?_
  refine Storage.first (g := 3) (b := ⟨4,[224,(read 32 (i.data.drop 0))],[]⟩) (t := s)
    rfl (by simp) ?_
  refine Storage.first (g := 3) (b := ⟨5,[((read 32 (i.data.drop 0)) >>> 224)],[]⟩) (t := s)
    rfl (by simp) ?_
  refine Storage.first (g := 3) (b := ⟨8,[313,((read 32 (i.data.drop 0)) >>> 224)],[]⟩) (t := s)
    rfl (by simp) ?_
  refine Storage.first (g := 8) (b := ⟨313,[((read 32 (i.data.drop 0)) >>> 224)],[]⟩) (t := s)
    (Storage.jump rfl (extendDest (c := kernel) client (by decide +kernel))) (by simp) ?_
  exact Storage.Path.refl _ _

theorem getTotal (i : Input) (e : Storage.Env) (s : Storage.State) :
    Storage.Plain code i e ⟨21,[],[]⟩ s 3
      ⟨23,[1],[]⟩ s := by
  refine Storage.first (g := 3) (b := ⟨23,[1],[]⟩) (t := s)
    rfl (by simp) ?_
  exact Storage.Path.refl _ _

theorem sendTotal (i : Input) (e : Storage.Env) (s : Storage.State) (v : Nat) :
    Storage.Plain code i e ⟨24,[v],[]⟩ s 11
      ⟨13,[v],[]⟩ s := by
  refine Storage.first (g := 3) (b := ⟨26,[13,v],[]⟩) (t := s)
    rfl (by simp) ?_
  refine Storage.first (g := 8) (b := ⟨13,[v],[]⟩) (t := s)
    (Storage.jump rfl (extendDest (c := kernel) client (by decide +kernel))) (by simp) ?_
  exact Storage.Path.refl _ _

theorem checkBalance (i : Input) (e : Storage.Env) (s : Storage.State) :
    Storage.Plain code i e ⟨28,[],[]⟩ s 28
      ⟨if ((read 32 (i.data.drop 4)) >>> 160) = 0 then 38 else 9,[(read 32 (i.data.drop 4))],[]⟩ s := by
  refine Storage.first (g := 3) (b := ⟨30,[4],[]⟩) (t := s)
    rfl (by simp) ?_
  refine Storage.first (g := 3) (b := ⟨31,[(read 32 (i.data.drop 4))],[]⟩) (t := s)
    rfl (by simp) ?_
  refine Storage.first (g := 3) (b := ⟨32,[(read 32 (i.data.drop 4)),(read 32 (i.data.drop 4))],[]⟩) (t := s)
    rfl (by simp) ?_
  refine Storage.first (g := 3) (b := ⟨34,[160,(read 32 (i.data.drop 4)),(read 32 (i.data.drop 4))],[]⟩) (t := s)
    rfl (by simp) ?_
  refine Storage.first (g := 3) (b := ⟨35,[((read 32 (i.data.drop 4)) >>> 160),(read 32 (i.data.drop 4))],[]⟩) (t := s)
    rfl (by simp) ?_
  refine Storage.first (g := 3) (b := ⟨37,[9,((read 32 (i.data.drop 4)) >>> 160),(read 32 (i.data.drop 4))],[]⟩) (t := s)
    rfl (by simp) ?_
  refine Storage.first (g := 10) (b := ⟨if ((read 32 (i.data.drop 4)) >>> 160) = 0 then 38 else 9,[(read 32 (i.data.drop 4))],[]⟩) (t := s)
    (Storage.branchWord rfl (extendDest (c := kernel) client (by decide +kernel))) (by simp) ?_
  exact Storage.Path.refl _ _

theorem getBalance (i : Input) (e : Storage.Env) (s : Storage.State) (a : Nat) :
    Storage.Plain code i e ⟨38,[a],[]⟩ s 6
      ⟨41,[((2 + a) % modulus)],[]⟩ s := by
  refine Storage.first (g := 3) (b := ⟨40,[2,a],[]⟩) (t := s)
    rfl (by simp) ?_
  refine Storage.first (g := 3) (b := ⟨41,[((2 + a) % modulus)],[]⟩) (t := s)
    rfl (by simp) ?_
  exact Storage.Path.refl _ _

theorem sendBalance (i : Input) (e : Storage.Env) (s : Storage.State) (v : Nat) :
    Storage.Plain code i e ⟨42,[v],[]⟩ s 11
      ⟨13,[v],[]⟩ s := by
  refine Storage.first (g := 3) (b := ⟨44,[13,v],[]⟩) (t := s)
    rfl (by simp) ?_
  refine Storage.first (g := 8) (b := ⟨13,[v],[]⟩) (t := s)
    (Storage.jump rfl (extendDest (c := kernel) client (by decide +kernel))) (by simp) ?_
  exact Storage.Path.refl _ _

theorem checkPair (i : Input) (e : Storage.Env) (s : Storage.State) :
    Storage.Plain code i e ⟨46,[],[]⟩ s 37
      ⟨if (((read 32 (i.data.drop 4)) ||| (read 32 (i.data.drop 36))) >>> 160) = 0 then 60 else 9,[(read 32 (i.data.drop 4))],[]⟩ s := by
  refine Storage.first (g := 3) (b := ⟨48,[4],[]⟩) (t := s)
    rfl (by simp) ?_
  refine Storage.first (g := 3) (b := ⟨49,[(read 32 (i.data.drop 4))],[]⟩) (t := s)
    rfl (by simp) ?_
  refine Storage.first (g := 3) (b := ⟨51,[36,(read 32 (i.data.drop 4))],[]⟩) (t := s)
    rfl (by simp) ?_
  refine Storage.first (g := 3) (b := ⟨52,[(read 32 (i.data.drop 36)),(read 32 (i.data.drop 4))],[]⟩) (t := s)
    rfl (by simp) ?_
  refine Storage.first (g := 3) (b := ⟨53,[(read 32 (i.data.drop 4)),(read 32 (i.data.drop 36)),(read 32 (i.data.drop 4))],[]⟩) (t := s)
    rfl (by simp) ?_
  refine Storage.first (g := 3) (b := ⟨54,[((read 32 (i.data.drop 4)) ||| (read 32 (i.data.drop 36))),(read 32 (i.data.drop 4))],[]⟩) (t := s)
    rfl (by simp) ?_
  refine Storage.first (g := 3) (b := ⟨56,[160,((read 32 (i.data.drop 4)) ||| (read 32 (i.data.drop 36))),(read 32 (i.data.drop 4))],[]⟩) (t := s)
    rfl (by simp) ?_
  refine Storage.first (g := 3) (b := ⟨57,[(((read 32 (i.data.drop 4)) ||| (read 32 (i.data.drop 36))) >>> 160),(read 32 (i.data.drop 4))],[]⟩) (t := s)
    rfl (by simp) ?_
  refine Storage.first (g := 3) (b := ⟨59,[9,(((read 32 (i.data.drop 4)) ||| (read 32 (i.data.drop 36))) >>> 160),(read 32 (i.data.drop 4))],[]⟩) (t := s)
    rfl (by simp) ?_
  refine Storage.first (g := 10) (b := ⟨if (((read 32 (i.data.drop 4)) ||| (read 32 (i.data.drop 36))) >>> 160) = 0 then 60 else 9,[(read 32 (i.data.drop 4))],[]⟩) (t := s)
    (Storage.branchWord rfl (extendDest (c := kernel) client (by decide +kernel))) (by simp) ?_
  exact Storage.Path.refl _ _

theorem getLimit (i : Input) (e : Storage.Env) (s : Storage.State) (a : Nat) :
    Storage.Plain code i e ⟨60,[a],[]⟩ s 82
      ⟨78,[((if 161 < 256 then (1 <<< 161) % modulus else 0) ||| (keccak (write 32 a ++ write 32 (read 32 (i.data.drop 36)))))],write 32 a ++ write 32 (read 32 (i.data.drop 36))⟩ s := by
  refine Storage.first (g := 2) (b := ⟨61,[0,a],[]⟩) (t := s)
    rfl (by simp) ?_
  refine Storage.first (g := 6) (b := ⟨62,[],write 32 a⟩) (t := s)
    (Storage.mstore (n := 0) rfl (by simp) (by decide) rfl) (by simp) ?_
  refine Storage.first (g := 3) (b := ⟨64,[36],write 32 a⟩) (t := s)
    rfl (by simp) ?_
  refine Storage.first (g := 3) (b := ⟨65,[(read 32 (i.data.drop 36))],write 32 a⟩) (t := s)
    rfl (by simp) ?_
  refine Storage.first (g := 3) (b := ⟨67,[32,(read 32 (i.data.drop 36))],write 32 a⟩) (t := s)
    rfl (by simp) ?_
  refine Storage.first (g := 6) (b := ⟨68,[],write 32 a ++ write 32 (read 32 (i.data.drop 36))⟩) (t := s)
    (Storage.mstore (n := 32) rfl (by simp) (by decide) rfl) (by simp) ?_
  refine Storage.first (g := 3) (b := ⟨70,[64],write 32 a ++ write 32 (read 32 (i.data.drop 36))⟩) (t := s)
    rfl (by simp) ?_
  refine Storage.first (g := 2) (b := ⟨71,[0,64],write 32 a ++ write 32 (read 32 (i.data.drop 36))⟩) (t := s)
    rfl (by simp) ?_
  refine Storage.first (g := 42) (b := ⟨72,[(keccak (write 32 a ++ write 32 (read 32 (i.data.drop 36))))],write 32 a ++ write 32 (read 32 (i.data.drop 36))⟩) (t := s)
    (Storage.hashPair rfl) (by simp) ?_
  refine Storage.first (g := 3) (b := ⟨74,[1,(keccak (write 32 a ++ write 32 (read 32 (i.data.drop 36))))],write 32 a ++ write 32 (read 32 (i.data.drop 36))⟩) (t := s)
    rfl (by simp) ?_
  refine Storage.first (g := 3) (b := ⟨76,[161,1,(keccak (write 32 a ++ write 32 (read 32 (i.data.drop 36))))],write 32 a ++ write 32 (read 32 (i.data.drop 36))⟩) (t := s)
    rfl (by simp) ?_
  refine Storage.first (g := 3) (b := ⟨77,[(if 161 < 256 then (1 <<< 161) % modulus else 0),(keccak (write 32 a ++ write 32 (read 32 (i.data.drop 36))))],write 32 a ++ write 32 (read 32 (i.data.drop 36))⟩) (t := s)
    rfl (by simp) ?_
  refine Storage.first (g := 3) (b := ⟨78,[((if 161 < 256 then (1 <<< 161) % modulus else 0) ||| (keccak (write 32 a ++ write 32 (read 32 (i.data.drop 36)))))],write 32 a ++ write 32 (read 32 (i.data.drop 36))⟩) (t := s)
    rfl (by simp) ?_
  exact Storage.Path.refl _ _

theorem sendLimit (i : Input) (e : Storage.Env) (s : Storage.State) (v x y : Nat) :
    Storage.Plain code i e ⟨79,[v],write 32 x ++ write 32 y⟩ s 11
      ⟨13,[v],write 32 x ++ write 32 y⟩ s := by
  refine Storage.first (g := 3) (b := ⟨81,[13,v],write 32 x ++ write 32 y⟩) (t := s)
    rfl (by simp) ?_
  refine Storage.first (g := 8) (b := ⟨13,[v],write 32 x ++ write 32 y⟩) (t := s)
    (Storage.jump rfl (extendDest (c := kernel) client (by decide +kernel))) (by simp) ?_
  exact Storage.Path.refl _ _

theorem checkSpender (i : Input) (e : Storage.Env) (s : Storage.State) :
    Storage.Plain code i e ⟨83,[],[]⟩ s 28
      ⟨if ((read 32 (i.data.drop 4)) >>> 160) = 0 then 93 else 9,[(read 32 (i.data.drop 4))],[]⟩ s := by
  refine Storage.first (g := 3) (b := ⟨85,[4],[]⟩) (t := s)
    rfl (by simp) ?_
  refine Storage.first (g := 3) (b := ⟨86,[(read 32 (i.data.drop 4))],[]⟩) (t := s)
    rfl (by simp) ?_
  refine Storage.first (g := 3) (b := ⟨87,[(read 32 (i.data.drop 4)),(read 32 (i.data.drop 4))],[]⟩) (t := s)
    rfl (by simp) ?_
  refine Storage.first (g := 3) (b := ⟨89,[160,(read 32 (i.data.drop 4)),(read 32 (i.data.drop 4))],[]⟩) (t := s)
    rfl (by simp) ?_
  refine Storage.first (g := 3) (b := ⟨90,[((read 32 (i.data.drop 4)) >>> 160),(read 32 (i.data.drop 4))],[]⟩) (t := s)
    rfl (by simp) ?_
  refine Storage.first (g := 3) (b := ⟨92,[9,((read 32 (i.data.drop 4)) >>> 160),(read 32 (i.data.drop 4))],[]⟩) (t := s)
    rfl (by simp) ?_
  refine Storage.first (g := 10) (b := ⟨if ((read 32 (i.data.drop 4)) >>> 160) = 0 then 93 else 9,[(read 32 (i.data.drop 4))],[]⟩) (t := s)
    (Storage.branchWord rfl (extendDest (c := kernel) client (by decide +kernel))) (by simp) ?_
  exact Storage.Path.refl _ _

theorem setLimit (i : Input) (e : Storage.Env) (s : Storage.State) (a : Nat) :
    Storage.Plain code i e ⟨93,[a],[]⟩ s 93
      ⟨115,[((if 161 < 256 then (1 <<< 161) % modulus else 0) ||| (keccak (write 32 e.caller ++ write 32 a))),(read 32 (i.data.drop 36)),(read 32 (i.data.drop 36)),e.caller,a],write 32 e.caller ++ write 32 a⟩ s := by
  refine Storage.first (g := 2) (b := ⟨94,[e.caller,a],[]⟩) (t := s)
    rfl (by simp) ?_
  refine Storage.first (g := 3) (b := ⟨95,[e.caller,e.caller,a],[]⟩) (t := s)
    rfl (by simp) ?_
  refine Storage.first (g := 2) (b := ⟨96,[0,e.caller,e.caller,a],[]⟩) (t := s)
    rfl (by simp) ?_
  refine Storage.first (g := 6) (b := ⟨97,[e.caller,a],write 32 e.caller⟩) (t := s)
    (Storage.mstore (n := 0) rfl (by simp) (by decide) rfl) (by simp) ?_
  refine Storage.first (g := 3) (b := ⟨98,[a,e.caller,a],write 32 e.caller⟩) (t := s)
    rfl (by simp) ?_
  refine Storage.first (g := 3) (b := ⟨100,[32,a,e.caller,a],write 32 e.caller⟩) (t := s)
    rfl (by simp) ?_
  refine Storage.first (g := 6) (b := ⟨101,[e.caller,a],write 32 e.caller ++ write 32 a⟩) (t := s)
    (Storage.mstore (n := 32) rfl (by simp) (by decide) rfl) (by simp) ?_
  refine Storage.first (g := 3) (b := ⟨103,[36,e.caller,a],write 32 e.caller ++ write 32 a⟩) (t := s)
    rfl (by simp) ?_
  refine Storage.first (g := 3) (b := ⟨104,[(read 32 (i.data.drop 36)),e.caller,a],write 32 e.caller ++ write 32 a⟩) (t := s)
    rfl (by simp) ?_
  refine Storage.first (g := 3) (b := ⟨105,[(read 32 (i.data.drop 36)),(read 32 (i.data.drop 36)),e.caller,a],write 32 e.caller ++ write 32 a⟩) (t := s)
    rfl (by simp) ?_
  refine Storage.first (g := 3) (b := ⟨107,[64,(read 32 (i.data.drop 36)),(read 32 (i.data.drop 36)),e.caller,a],write 32 e.caller ++ write 32 a⟩) (t := s)
    rfl (by simp) ?_
  refine Storage.first (g := 2) (b := ⟨108,[0,64,(read 32 (i.data.drop 36)),(read 32 (i.data.drop 36)),e.caller,a],write 32 e.caller ++ write 32 a⟩) (t := s)
    rfl (by simp) ?_
  refine Storage.first (g := 42) (b := ⟨109,[(keccak (write 32 e.caller ++ write 32 a)),(read 32 (i.data.drop 36)),(read 32 (i.data.drop 36)),e.caller,a],write 32 e.caller ++ write 32 a⟩) (t := s)
    (Storage.hashPair rfl) (by simp) ?_
  refine Storage.first (g := 3) (b := ⟨111,[1,(keccak (write 32 e.caller ++ write 32 a)),(read 32 (i.data.drop 36)),(read 32 (i.data.drop 36)),e.caller,a],write 32 e.caller ++ write 32 a⟩) (t := s)
    rfl (by simp) ?_
  refine Storage.first (g := 3) (b := ⟨113,[161,1,(keccak (write 32 e.caller ++ write 32 a)),(read 32 (i.data.drop 36)),(read 32 (i.data.drop 36)),e.caller,a],write 32 e.caller ++ write 32 a⟩) (t := s)
    rfl (by simp) ?_
  refine Storage.first (g := 3) (b := ⟨114,[(if 161 < 256 then (1 <<< 161) % modulus else 0),(keccak (write 32 e.caller ++ write 32 a)),(read 32 (i.data.drop 36)),(read 32 (i.data.drop 36)),e.caller,a],write 32 e.caller ++ write 32 a⟩) (t := s)
    rfl (by simp) ?_
  refine Storage.first (g := 3) (b := ⟨115,[((if 161 < 256 then (1 <<< 161) % modulus else 0) ||| (keccak (write 32 e.caller ++ write 32 a))),(read 32 (i.data.drop 36)),(read 32 (i.data.drop 36)),e.caller,a],write 32 e.caller ++ write 32 a⟩) (t := s)
    rfl (by simp) ?_
  exact Storage.Path.refl _ _

theorem approved (i : Input) (e : Storage.Env) (s : Storage.State) (n a b x y : Nat) :
    Storage.Plain code i e ⟨116,[n,a,b],write 32 x ++ write 32 y⟩ s 19
      ⟨266,[(read 32 ((image client).drop 119)),a,b],write 32 n ++ write 32 y⟩ s := by
  refine Storage.first (g := 2) (b := ⟨117,[0,n,a,b],write 32 x ++ write 32 y⟩) (t := s)
    rfl (by simp) ?_
  refine Storage.first (g := 3) (b := ⟨118,[a,b],write 32 n ++ write 32 y⟩) (t := s)
    (Storage.mstore (n := 64) rfl (by simp) (by decide) rfl) (by simp) ?_
  refine Storage.first (g := 3) (b := ⟨151,[(read 32 ((image client).drop 119)),a,b],write 32 n ++ write 32 y⟩) (t := s)
    rfl (by simp) ?_
  refine Storage.first (g := 3) (b := ⟨154,[266,(read 32 ((image client).drop 119)),a,b],write 32 n ++ write 32 y⟩) (t := s)
    rfl (by simp) ?_
  refine Storage.first (g := 8) (b := ⟨266,[(read 32 ((image client).drop 119)),a,b],write 32 n ++ write 32 y⟩) (t := s)
    (Storage.jump rfl (extendDest (c := kernel) client (by decide +kernel))) (by simp) ?_
  exact Storage.Path.refl _ _

theorem checkFrom (i : Input) (e : Storage.Env) (s : Storage.State) :
    Storage.Plain code i e ⟨156,[],[]⟩ s 43
      ⟨if (((read 32 (i.data.drop 4)) ||| (read 32 (i.data.drop 36))) >>> 160) = 0 then 173 else 9,[(read 32 (i.data.drop 4)),(read 32 (i.data.drop 36)),1],[]⟩ s := by
  refine Storage.first (g := 3) (b := ⟨158,[1],[]⟩) (t := s)
    rfl (by simp) ?_
  refine Storage.first (g := 3) (b := ⟨160,[36,1],[]⟩) (t := s)
    rfl (by simp) ?_
  refine Storage.first (g := 3) (b := ⟨161,[(read 32 (i.data.drop 36)),1],[]⟩) (t := s)
    rfl (by simp) ?_
  refine Storage.first (g := 3) (b := ⟨163,[4,(read 32 (i.data.drop 36)),1],[]⟩) (t := s)
    rfl (by simp) ?_
  refine Storage.first (g := 3) (b := ⟨164,[(read 32 (i.data.drop 4)),(read 32 (i.data.drop 36)),1],[]⟩) (t := s)
    rfl (by simp) ?_
  refine Storage.first (g := 3) (b := ⟨165,[(read 32 (i.data.drop 36)),(read 32 (i.data.drop 4)),(read 32 (i.data.drop 36)),1],[]⟩) (t := s)
    rfl (by simp) ?_
  refine Storage.first (g := 3) (b := ⟨166,[(read 32 (i.data.drop 4)),(read 32 (i.data.drop 36)),(read 32 (i.data.drop 4)),(read 32 (i.data.drop 36)),1],[]⟩) (t := s)
    rfl (by simp) ?_
  refine Storage.first (g := 3) (b := ⟨167,[((read 32 (i.data.drop 4)) ||| (read 32 (i.data.drop 36))),(read 32 (i.data.drop 4)),(read 32 (i.data.drop 36)),1],[]⟩) (t := s)
    rfl (by simp) ?_
  refine Storage.first (g := 3) (b := ⟨169,[160,((read 32 (i.data.drop 4)) ||| (read 32 (i.data.drop 36))),(read 32 (i.data.drop 4)),(read 32 (i.data.drop 36)),1],[]⟩) (t := s)
    rfl (by simp) ?_
  refine Storage.first (g := 3) (b := ⟨170,[(((read 32 (i.data.drop 4)) ||| (read 32 (i.data.drop 36))) >>> 160),(read 32 (i.data.drop 4)),(read 32 (i.data.drop 36)),1],[]⟩) (t := s)
    rfl (by simp) ?_
  refine Storage.first (g := 3) (b := ⟨172,[9,(((read 32 (i.data.drop 4)) ||| (read 32 (i.data.drop 36))) >>> 160),(read 32 (i.data.drop 4)),(read 32 (i.data.drop 36)),1],[]⟩) (t := s)
    rfl (by simp) ?_
  refine Storage.first (g := 10) (b := ⟨if (((read 32 (i.data.drop 4)) ||| (read 32 (i.data.drop 36))) >>> 160) = 0 then 173 else 9,[(read 32 (i.data.drop 4)),(read 32 (i.data.drop 36)),1],[]⟩) (t := s)
    (Storage.branchWord rfl (extendDest (c := kernel) client (by decide +kernel))) (by simp) ?_
  exact Storage.Path.refl _ _

theorem fromArgs (i : Input) (e : Storage.Env) (s : Storage.State) (a b : Nat) :
    Storage.Plain code i e ⟨173,[a,b,1],[]⟩ s 17
      ⟨195,[(read 32 (i.data.drop 68)),a,b,1],[]⟩ s := by
  refine Storage.first (g := 3) (b := ⟨175,[68,a,b,1],[]⟩) (t := s)
    rfl (by simp) ?_
  refine Storage.first (g := 3) (b := ⟨176,[(read 32 (i.data.drop 68)),a,b,1],[]⟩) (t := s)
    rfl (by simp) ?_
  refine Storage.first (g := 3) (b := ⟨178,[195,(read 32 (i.data.drop 68)),a,b,1],[]⟩) (t := s)
    rfl (by simp) ?_
  refine Storage.first (g := 8) (b := ⟨195,[(read 32 (i.data.drop 68)),a,b,1],[]⟩) (t := s)
    (Storage.jump rfl (extendDest (c := kernel) client (by decide +kernel))) (by simp) ?_
  exact Storage.Path.refl _ _

theorem checkReceiver (i : Input) (e : Storage.Env) (s : Storage.State) :
    Storage.Plain code i e ⟨180,[],[]⟩ s 30
      ⟨if ((read 32 (i.data.drop 4)) >>> 160) = 0 then 191 else 9,[(read 32 (i.data.drop 4)),0],[]⟩ s := by
  refine Storage.first (g := 2) (b := ⟨181,[0],[]⟩) (t := s)
    rfl (by simp) ?_
  refine Storage.first (g := 3) (b := ⟨183,[4,0],[]⟩) (t := s)
    rfl (by simp) ?_
  refine Storage.first (g := 3) (b := ⟨184,[(read 32 (i.data.drop 4)),0],[]⟩) (t := s)
    rfl (by simp) ?_
  refine Storage.first (g := 3) (b := ⟨185,[(read 32 (i.data.drop 4)),(read 32 (i.data.drop 4)),0],[]⟩) (t := s)
    rfl (by simp) ?_
  refine Storage.first (g := 3) (b := ⟨187,[160,(read 32 (i.data.drop 4)),(read 32 (i.data.drop 4)),0],[]⟩) (t := s)
    rfl (by simp) ?_
  refine Storage.first (g := 3) (b := ⟨188,[((read 32 (i.data.drop 4)) >>> 160),(read 32 (i.data.drop 4)),0],[]⟩) (t := s)
    rfl (by simp) ?_
  refine Storage.first (g := 3) (b := ⟨190,[9,((read 32 (i.data.drop 4)) >>> 160),(read 32 (i.data.drop 4)),0],[]⟩) (t := s)
    rfl (by simp) ?_
  refine Storage.first (g := 10) (b := ⟨if ((read 32 (i.data.drop 4)) >>> 160) = 0 then 191 else 9,[(read 32 (i.data.drop 4)),0],[]⟩) (t := s)
    (Storage.branchWord rfl (extendDest (c := kernel) client (by decide +kernel))) (by simp) ?_
  exact Storage.Path.refl _ _

theorem sendArgs (i : Input) (e : Storage.Env) (s : Storage.State) (b : Nat) :
    Storage.Plain code i e ⟨191,[b,0],[]⟩ s 8
      ⟨195,[(read 32 (i.data.drop 36)),e.caller,b,0],[]⟩ s := by
  refine Storage.first (g := 2) (b := ⟨192,[e.caller,b,0],[]⟩) (t := s)
    rfl (by simp) ?_
  refine Storage.first (g := 3) (b := ⟨194,[36,e.caller,b,0],[]⟩) (t := s)
    rfl (by simp) ?_
  refine Storage.first (g := 3) (b := ⟨195,[(read 32 (i.data.drop 36)),e.caller,b,0],[]⟩) (t := s)
    rfl (by simp) ?_
  exact Storage.Path.refl _ _

theorem getFunds (i : Input) (e : Storage.Env) (s : Storage.State) (n a b f : Nat) :
    Storage.Plain code i e ⟨195,[n,a,b,f],[]⟩ s 13
      ⟨201,[((2 + a) % modulus),((2 + a) % modulus),n,a,b,f],[]⟩ s := by
  refine Storage.first (g := 1) (b := ⟨196,[n,a,b,f],[]⟩) (t := s)
    rfl (by simp) ?_
  refine Storage.first (g := 3) (b := ⟨197,[a,n,a,b,f],[]⟩) (t := s)
    rfl (by simp) ?_
  refine Storage.first (g := 3) (b := ⟨199,[2,a,n,a,b,f],[]⟩) (t := s)
    rfl (by simp) ?_
  refine Storage.first (g := 3) (b := ⟨200,[((2 + a) % modulus),n,a,b,f],[]⟩) (t := s)
    rfl (by simp) ?_
  refine Storage.first (g := 3) (b := ⟨201,[((2 + a) % modulus),((2 + a) % modulus),n,a,b,f],[]⟩) (t := s)
    rfl (by simp) ?_
  exact Storage.Path.refl _ _

theorem enough (i : Input) (e : Storage.Env) (s : Storage.State) (v k n a b f : Nat) :
    Storage.Plain code i e ⟨202,[v,k,n,a,b,f],[]⟩ s 22
      ⟨if v < n then 9 else 208,[v,k,n,a,b,f],[]⟩ s := by
  refine Storage.first (g := 3) (b := ⟨203,[n,v,k,n,a,b,f],[]⟩) (t := s)
    rfl (by simp) ?_
  refine Storage.first (g := 3) (b := ⟨204,[v,n,v,k,n,a,b,f],[]⟩) (t := s)
    rfl (by simp) ?_
  refine Storage.first (g := 3) (b := ⟨205,[flag (v < n),v,k,n,a,b,f],[]⟩) (t := s)
    rfl (by simp) ?_
  refine Storage.first (g := 3) (b := ⟨207,[9,flag (v < n),v,k,n,a,b,f],[]⟩) (t := s)
    rfl (by simp) ?_
  refine Storage.first (g := 10) (b := ⟨if v < n then 9 else 208,[v,k,n,a,b,f],[]⟩) (t := s)
    (Storage.branchFlag rfl (extendDest (c := kernel) client (by decide +kernel))) (by simp) ?_
  exact Storage.Path.refl _ _

theorem subtract (i : Input) (e : Storage.Env) (s : Storage.State) (v k n a b f : Nat) :
    Storage.Plain code i e ⟨208,[v,k,n,a,b,f],[]⟩ s 12
      ⟨212,[k,((v + modulus - n) % modulus),n,a,b,f],[]⟩ s := by
  refine Storage.first (g := 3) (b := ⟨209,[n,v,k,n,a,b,f],[]⟩) (t := s)
    rfl (by simp) ?_
  refine Storage.first (g := 3) (b := ⟨210,[v,n,k,n,a,b,f],[]⟩) (t := s)
    rfl (by simp) ?_
  refine Storage.first (g := 3) (b := ⟨211,[((v + modulus - n) % modulus),k,n,a,b,f],[]⟩) (t := s)
    rfl (by simp) ?_
  refine Storage.first (g := 3) (b := ⟨212,[k,((v + modulus - n) % modulus),n,a,b,f],[]⟩) (t := s)
    rfl (by simp) ?_
  exact Storage.Path.refl _ _

theorem getCurrent (i : Input) (e : Storage.Env) (s : Storage.State) (n a b f : Nat) :
    Storage.Plain code i e ⟨213,[n,a,b,f],[]⟩ s 12
      ⟨218,[((2 + b) % modulus),((2 + b) % modulus),n,a,b,f],[]⟩ s := by
  refine Storage.first (g := 3) (b := ⟨214,[b,n,a,b,f],[]⟩) (t := s)
    rfl (by simp) ?_
  refine Storage.first (g := 3) (b := ⟨216,[2,b,n,a,b,f],[]⟩) (t := s)
    rfl (by simp) ?_
  refine Storage.first (g := 3) (b := ⟨217,[((2 + b) % modulus),n,a,b,f],[]⟩) (t := s)
    rfl (by simp) ?_
  refine Storage.first (g := 3) (b := ⟨218,[((2 + b) % modulus),((2 + b) % modulus),n,a,b,f],[]⟩) (t := s)
    rfl (by simp) ?_
  exact Storage.Path.refl _ _

theorem increase (i : Input) (e : Storage.Env) (s : Storage.State) (v k n a b f : Nat) :
    Storage.Plain code i e ⟨219,[v,k,n,a,b,f],[]⟩ s 9
      ⟨222,[k,((n + v) % modulus),n,a,b,f],[]⟩ s := by
  refine Storage.first (g := 3) (b := ⟨220,[n,v,k,n,a,b,f],[]⟩) (t := s)
    rfl (by simp) ?_
  refine Storage.first (g := 3) (b := ⟨221,[((n + v) % modulus),k,n,a,b,f],[]⟩) (t := s)
    rfl (by simp) ?_
  refine Storage.first (g := 3) (b := ⟨222,[k,((n + v) % modulus),n,a,b,f],[]⟩) (t := s)
    rfl (by simp) ?_
  exact Storage.Path.refl _ _

theorem delegated (i : Input) (e : Storage.Env) (s : Storage.State) (n a b f : Nat) :
    Storage.Plain code i e ⟨223,[n,a,b,f],[]⟩ s 16
      ⟨if f = 0 then 228 else 279,[a,b,n],[]⟩ s := by
  refine Storage.first (g := 3) (b := ⟨224,[f,a,b,n],[]⟩) (t := s)
    rfl (by simp) ?_
  refine Storage.first (g := 3) (b := ⟨227,[279,f,a,b,n],[]⟩) (t := s)
    rfl (by simp) ?_
  refine Storage.first (g := 10) (b := ⟨if f = 0 then 228 else 279,[a,b,n],[]⟩) (t := s)
    (Storage.branchWord rfl (extendDest (c := kernel) client (by decide +kernel))) (by simp) ?_
  exact Storage.Path.refl _ _

theorem paid (i : Input) (e : Storage.Env) (s : Storage.State) (a b n : Nat) :
    Storage.Plain code i e ⟨228,[a,b,n],[]⟩ s 18
      ⟨266,[(read 32 ((image client).drop 234)),a,b],write 32 n⟩ s := by
  refine Storage.first (g := 1) (b := ⟨229,[a,b,n],[]⟩) (t := s)
    rfl (by simp) ?_
  refine Storage.first (g := 3) (b := ⟨230,[n,b,a],[]⟩) (t := s)
    rfl (by simp) ?_
  refine Storage.first (g := 2) (b := ⟨231,[0,n,b,a],[]⟩) (t := s)
    rfl (by simp) ?_
  refine Storage.first (g := 6) (b := ⟨232,[b,a],write 32 n⟩) (t := s)
    (Storage.mstore (n := 0) rfl (by simp) (by decide) rfl) (by simp) ?_
  refine Storage.first (g := 3) (b := ⟨233,[a,b],write 32 n⟩) (t := s)
    rfl (by simp) ?_
  refine Storage.first (g := 3) (b := ⟨266,[(read 32 ((image client).drop 234)),a,b],write 32 n⟩) (t := s)
    rfl (by simp) ?_
  exact Storage.Path.refl _ _

theorem paidFrom (i : Input) (e : Storage.Env) (s : Storage.State) (a b n x y : Nat) :
    Storage.Plain code i e ⟨228,[a,b,n],write 32 x ++ write 32 y⟩ s 15
      ⟨266,[(read 32 ((image client).drop 234)),a,b],write 32 n ++ write 32 y⟩ s := by
  refine Storage.first (g := 1) (b := ⟨229,[a,b,n],write 32 x ++ write 32 y⟩) (t := s)
    rfl (by simp) ?_
  refine Storage.first (g := 3) (b := ⟨230,[n,b,a],write 32 x ++ write 32 y⟩) (t := s)
    rfl (by simp) ?_
  refine Storage.first (g := 2) (b := ⟨231,[0,n,b,a],write 32 x ++ write 32 y⟩) (t := s)
    rfl (by simp) ?_
  refine Storage.first (g := 3) (b := ⟨232,[b,a],write 32 n ++ write 32 y⟩) (t := s)
    (Storage.mstore (n := 64) rfl (by simp) (by decide) rfl) (by simp) ?_
  refine Storage.first (g := 3) (b := ⟨233,[a,b],write 32 n ++ write 32 y⟩) (t := s)
    rfl (by simp) ?_
  refine Storage.first (g := 3) (b := ⟨266,[(read 32 ((image client).drop 234)),a,b],write 32 n ++ write 32 y⟩) (t := s)
    rfl (by simp) ?_
  exact Storage.Path.refl _ _

theorem getCeiling (i : Input) (e : Storage.Env) (s : Storage.State) (a b n : Nat) :
    Storage.Plain code i e ⟨279,[a,b,n],[]⟩ s 85
      ⟨298,[((if 161 < 256 then (1 <<< 161) % modulus else 0) ||| (keccak (write 32 a ++ write 32 e.caller))),((if 161 < 256 then (1 <<< 161) % modulus else 0) ||| (keccak (write 32 a ++ write 32 e.caller))),a,b,n],write 32 a ++ write 32 e.caller⟩ s := by
  refine Storage.first (g := 1) (b := ⟨280,[a,b,n],[]⟩) (t := s)
    rfl (by simp) ?_
  refine Storage.first (g := 3) (b := ⟨281,[a,a,b,n],[]⟩) (t := s)
    rfl (by simp) ?_
  refine Storage.first (g := 2) (b := ⟨282,[0,a,a,b,n],[]⟩) (t := s)
    rfl (by simp) ?_
  refine Storage.first (g := 6) (b := ⟨283,[a,b,n],write 32 a⟩) (t := s)
    (Storage.mstore (n := 0) rfl (by simp) (by decide) rfl) (by simp) ?_
  refine Storage.first (g := 2) (b := ⟨284,[e.caller,a,b,n],write 32 a⟩) (t := s)
    rfl (by simp) ?_
  refine Storage.first (g := 3) (b := ⟨286,[32,e.caller,a,b,n],write 32 a⟩) (t := s)
    rfl (by simp) ?_
  refine Storage.first (g := 6) (b := ⟨287,[a,b,n],write 32 a ++ write 32 e.caller⟩) (t := s)
    (Storage.mstore (n := 32) rfl (by simp) (by decide) rfl) (by simp) ?_
  refine Storage.first (g := 3) (b := ⟨289,[64,a,b,n],write 32 a ++ write 32 e.caller⟩) (t := s)
    rfl (by simp) ?_
  refine Storage.first (g := 2) (b := ⟨290,[0,64,a,b,n],write 32 a ++ write 32 e.caller⟩) (t := s)
    rfl (by simp) ?_
  refine Storage.first (g := 42) (b := ⟨291,[(keccak (write 32 a ++ write 32 e.caller)),a,b,n],write 32 a ++ write 32 e.caller⟩) (t := s)
    (Storage.hashPair rfl) (by simp) ?_
  refine Storage.first (g := 3) (b := ⟨293,[1,(keccak (write 32 a ++ write 32 e.caller)),a,b,n],write 32 a ++ write 32 e.caller⟩) (t := s)
    rfl (by simp) ?_
  refine Storage.first (g := 3) (b := ⟨295,[161,1,(keccak (write 32 a ++ write 32 e.caller)),a,b,n],write 32 a ++ write 32 e.caller⟩) (t := s)
    rfl (by simp) ?_
  refine Storage.first (g := 3) (b := ⟨296,[(if 161 < 256 then (1 <<< 161) % modulus else 0),(keccak (write 32 a ++ write 32 e.caller)),a,b,n],write 32 a ++ write 32 e.caller⟩) (t := s)
    rfl (by simp) ?_
  refine Storage.first (g := 3) (b := ⟨297,[((if 161 < 256 then (1 <<< 161) % modulus else 0) ||| (keccak (write 32 a ++ write 32 e.caller))),a,b,n],write 32 a ++ write 32 e.caller⟩) (t := s)
    rfl (by simp) ?_
  refine Storage.first (g := 3) (b := ⟨298,[((if 161 < 256 then (1 <<< 161) % modulus else 0) ||| (keccak (write 32 a ++ write 32 e.caller))),((if 161 < 256 then (1 <<< 161) % modulus else 0) ||| (keccak (write 32 a ++ write 32 e.caller))),a,b,n],write 32 a ++ write 32 e.caller⟩) (t := s)
    rfl (by simp) ?_
  exact Storage.Path.refl _ _

theorem permitted (i : Input) (e : Storage.Env) (s : Storage.State) (v k a b n x y : Nat) :
    Storage.Plain code i e ⟨299,[v,k,a,b,n],write 32 x ++ write 32 y⟩ s 22
      ⟨if v < n then 9 else 305,[v,k,a,b,n],write 32 x ++ write 32 y⟩ s := by
  refine Storage.first (g := 3) (b := ⟨300,[n,v,k,a,b,n],write 32 x ++ write 32 y⟩) (t := s)
    rfl (by simp) ?_
  refine Storage.first (g := 3) (b := ⟨301,[v,n,v,k,a,b,n],write 32 x ++ write 32 y⟩) (t := s)
    rfl (by simp) ?_
  refine Storage.first (g := 3) (b := ⟨302,[flag (v < n),v,k,a,b,n],write 32 x ++ write 32 y⟩) (t := s)
    rfl (by simp) ?_
  refine Storage.first (g := 3) (b := ⟨304,[9,flag (v < n),v,k,a,b,n],write 32 x ++ write 32 y⟩) (t := s)
    rfl (by simp) ?_
  refine Storage.first (g := 10) (b := ⟨if v < n then 9 else 305,[v,k,a,b,n],write 32 x ++ write 32 y⟩) (t := s)
    (Storage.branchFlag rfl (extendDest (c := kernel) client (by decide +kernel))) (by simp) ?_
  exact Storage.Path.refl _ _

theorem decrease (i : Input) (e : Storage.Env) (s : Storage.State) (v k a b n x y : Nat) :
    Storage.Plain code i e ⟨305,[v,k,a,b,n],write 32 x ++ write 32 y⟩ s 12
      ⟨309,[k,((v + modulus - n) % modulus),a,b,n],write 32 x ++ write 32 y⟩ s := by
  refine Storage.first (g := 3) (b := ⟨306,[n,v,k,a,b,n],write 32 x ++ write 32 y⟩) (t := s)
    rfl (by simp) ?_
  refine Storage.first (g := 3) (b := ⟨307,[v,n,k,a,b,n],write 32 x ++ write 32 y⟩) (t := s)
    rfl (by simp) ?_
  refine Storage.first (g := 3) (b := ⟨308,[((v + modulus - n) % modulus),k,a,b,n],write 32 x ++ write 32 y⟩) (t := s)
    rfl (by simp) ?_
  refine Storage.first (g := 3) (b := ⟨309,[k,((v + modulus - n) % modulus),a,b,n],write 32 x ++ write 32 y⟩) (t := s)
    rfl (by simp) ?_
  exact Storage.Path.refl _ _

theorem deducted (i : Input) (e : Storage.Env) (s : Storage.State) (a b n x y : Nat) :
    Storage.Plain code i e ⟨310,[a,b,n],write 32 x ++ write 32 y⟩ s 11
      ⟨228,[a,b,n],write 32 x ++ write 32 y⟩ s := by
  refine Storage.first (g := 3) (b := ⟨312,[228,a,b,n],write 32 x ++ write 32 y⟩) (t := s)
    rfl (by simp) ?_
  refine Storage.first (g := 8) (b := ⟨228,[a,b,n],write 32 x ++ write 32 y⟩) (t := s)
    (Storage.jump rfl (extendDest (c := kernel) client (by decide +kernel))) (by simp) ?_
  exact Storage.Path.refl _ _

end Paths

def fragment : LP.Fragment code where
  reject := 9
  reply := 13
  supply := 21
  total := 23
  owner := 38
  balance := 41
  pair := 60
  limitPC := 78
  spender := 93
  approveWrite := 115
  fromPair := 173
  receiver := 191
  movePC := 195
  funds := 201
  debit := 208
  debitWrite := 212
  current := 218
  creditWrite := 222
  sent := 228
  log := 266
  spend := 279
  ceiling := 298
  deduct := 305
  spendWrite := 309
  approvalData := 119
  transferData := 234
  rejectValid := Bool.and_eq_true_iff.mpr
    ⟨rfl,decide_eq_true (extendDest (c := kernel) client (by decide +kernel))⟩
  emitValid := rfl
  replyDest := rfl
  replyValid := rfl
  approvalTopic := Eq.trans (b := read 32 (kernel.drop 119)) rfl (by decide +kernel)
  transferTopic := Eq.trans (b := read 32 (kernel.drop 234)) rfl (by decide +kernel)
  totalOp := rfl
  balanceOp := rfl
  limitOp := rfl
  fundsOp := rfl
  currentOp := rfl
  ceilingOp := rfl
  approveWriteOp := rfl
  debitWriteOp := rfl
  creditWriteOp := rfl
  spendWriteOp := rfl
  getTotal := Paths.getTotal client
  sendTotal := Paths.sendTotal client
  getBalance := Paths.getBalance client
  sendBalance := Paths.sendBalance client
  getLimit := Paths.getLimit client
  sendLimit := Paths.sendLimit client
  setLimit := Paths.setLimit client
  approved := Paths.approved client
  fromArgs := Paths.fromArgs client
  sendArgs := Paths.sendArgs client
  getFunds := Paths.getFunds client
  enough := Paths.enough client
  subtract := Paths.subtract client
  getCurrent := Paths.getCurrent client
  increase := Paths.increase client
  delegated := Paths.delegated client
  paid := Paths.paid client
  paidFrom := Paths.paidFrom client
  getCeiling := Paths.getCeiling client
  permitted := Paths.permitted client
  decrease := Paths.decrease client
  deducted := Paths.deducted client

end FormalEVM.IR.Ledger
