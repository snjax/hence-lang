import Hence.Core.Exec.Lower

open Hence.Core.Exec

private def idx : W := .bin .and (.lit 255) (.var 0)
private def twice : W := .bin .add idx idx
private def grid : Hence.Core.Storage.Row := ⟨0,[⟨256,256,0⟩,⟨256,1,0⟩]⟩

#guard rowKeys [] ⟨0,[⟨256,2,0⟩]⟩ twice == some [idx]
#guard rowKeys [] ⟨0,[⟨255,2,0⟩]⟩ twice == none
#guard rowKeys [] ⟨0,[⟨256,2,0⟩]⟩ (.bin .add idx (.var 1)) == none
#guard rowKeys [] ⟨0,[]⟩ (.bin .mul (.lit 0) (.var 0)) == some []
#guard rowKeys [] grid (.bin .add (.bin .mul (.lit 256) idx) idx) == some [idx,idx]

open Hence.Core.Storage

-- The whole rectangle has to be disjoint, including the last coordinate.
private def mixed (base : Nat) (rest : List Entry := []) : Layout :=
  { entries := .hashed 0 [32,32] 1 :: .chain { grid with start := base } [] :: rest }

#guard (mixed 1 [.scalar [0,65537]]).check
#guard !(mixed 1 [.scalar [65536]]).check
#guard !(mixed 1 [.direct [65536] 8]).check
#guard !(mixed 1 [.chain grid []]).check
#guard (mixed (2^161-65536)).check
#guard !(mixed (2^161-65535)).check
#guard !(mixed (2^256)).check
#guard !(mixed 1 [.chain ⟨65537,[⟨2,1,0⟩,⟨2,1,0⟩]⟩ []]).check
#guard !(mixed 1 [.chain ⟨65537,[]⟩ [(some 32,⟨0,[]⟩)]]).check
