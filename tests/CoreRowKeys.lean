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
