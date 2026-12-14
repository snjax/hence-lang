import FormalEVM.Proof.LogOps
import FormalEVM.Market.Done
import FormalEVM.Market.LiquidityPaths
import FormalEVM.World.GatedStorage

namespace FormalEVM.Market.Liquidity
open World World.Execution

def addTag := 0x06239653922ac7bea6aa2b19dc486b9361821d37712eb796adfd38d81de278ca
def removeTag := 0x0fbf06c058b90cb038a618f8c2acbf6145f8b3570fd1fa56abb8f0f3f05b36e8
def transferTag := 0xddf252ad1be2c89b69c2b068fc378daa952ba7f163c4a11628f55a4df523b3ef

def poolLog (owner tag caller eth tokens : Nat) : EVM.Storage.Log :=
  ⟨owner,[tag,caller,eth,tokens],[]⟩

def unitLog (owner src dst n : Nat) : EVM.Storage.Log :=
  ⟨owner,[transferTag,src,dst],EVM.write 32 n⟩

def logged (p : Process) (events : List EVM.Storage.Log) :=
  let j := p.journal
  let l := j.ledger.state
  {j with ledger := {j.ledger with state := {l with logs := l.logs ++ events}}}

def added (p : Process) (tokens minted : Nat) :=
  logged p [poolLog p.env.owner addTag p.env.sender p.env.value tokens,
    unitLog p.env.owner 0 p.env.sender minted]

def removed (p : Process) (eth tokens : Nat) :=
  logged p [poolLog p.env.owner removeTag p.env.sender eth tokens,
    unitLog p.env.owner p.env.sender 0 (EVM.read 32 (p.env.data.drop 4))]

def addEnd (p : Process) (tokens minted : Nat) :=
  writeTransient (added p tokens minted) p.env.owner 0 0

def removeEnd (p : Process) (eth tokens : Nat) :=
  writeTransient (removed p eth tokens) p.env.owner 0 0


open EVM
set_option maxRecDepth 24000
set_option maxHeartbeats 1000000

def wordAtZero (m : EVM.Bytes) (x : Nat) := write 32 x ++ m.drop 32

theorem wordAtZero_eq (m : EVM.Bytes) (x : Nat) : put m 0 (write 32 x) = wordAtZero m x := by
  have ne : write 32 x ≠ [] := by
    intro h
    have len := write_length 32 x
    rw [h] at len
    contradiction
  simp [put,slice,ne,wordAtZero]

theorem wordAtZero_fits (m : EVM.Bytes) (x : Nat) : 0+32 ≤ (wordAtZero m x).length := by
  simp [wordAtZero]

theorem unitEvent {pc : Nat} {xs : List Nat} {i : Input} {e : Storage.Env} {s : Storage.State}
    (src dst x : Nat) (m : EVM.Bytes) (op : (code[pc]?.getD 0).toNat = 0xa3)
    (room : xs.length ≤ 1024) (rw : e.static = false) :
    Storage.Plain code i e ⟨pc,0::32::transferTag::src::dst::xs,wordAtZero m x⟩ s 1756
      ⟨pc+1,xs,wordAtZero m x⟩ {s with logs := s.logs ++ [unitLog e.self src dst x]} := by
  have path := Storage.logThree (s:=s) (i:=i) transferTag src dst op room rw (wordAtZero_fits m x)
  have take := List.take_left (l₁ := write 32 x) (l₂ := m.drop 32)
  rw [write_length] at take
  rw [sliceTaken (wordAtZero_fits m x),List.drop_zero,wordAtZero,take] at path
  exact path

end FormalEVM.Market.Liquidity
