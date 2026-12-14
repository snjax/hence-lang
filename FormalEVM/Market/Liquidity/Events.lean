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

end FormalEVM.Market.Liquidity
