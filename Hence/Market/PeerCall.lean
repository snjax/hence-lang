import Hence.Market.Layout
import Hence.Market.PeerAssembly

namespace Hence.Market.Peer
open World World.Execution
set_option maxRecDepth 65000
set_option maxHeartbeats 4700000

namespace Mode
variable (mode : Mode)

def one (i : EVM.Input) := first mode.selector (word i mode.offset)

def two (i : EVM.Input) := mode.one i ++ EVM.write 32 (word i 100)

def cost (i : EVM.Input) (m : Bytes) :=
  1 + headFee mode.selector m +
    (9 + storeFee (mode.one i ++ m.drop 36) 36) +
    6 + storeFee (mode.two i ++ m.drop 68) 68 + 16

private theorem head : Head code (mode.start+1) mode.selector mode.offset := by
  cases mode with
  | input => exact ⟨rfl,by decide +kernel,rfl,rfl,rfl,rfl,rfl,⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩
  | output sold =>
    change Head code (Layout.roCollected + 1) 0x0b573638 4
    exact ⟨rfl,by decide +kernel,rfl,rfl,rfl,rfl,rfl,⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩

private theorem second : Argument code (mode.start+17) 100 36 := by
  cases mode <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

private theorem recipientWord (i : EVM.Input) (value : Nat) (peer recipient : Address)
    (xs : List Nat) (m : Bytes) (width : (mode.stack value peer recipient xs).length ≤ 1017) :
    let s := mode.stack value peer recipient xs
    EVM.Path code i ⟨mode.start+23,s,m⟩ 6 ⟨mode.start+26,68::recipient.val::s,m⟩ := by
  let s := mode.stack value peer recipient xs
  refine EVM.Path.first (g:=3) (b:=⟨mode.start+24,recipient.val::s,m⟩)
    (by cases mode <;> rfl) (by simp [s];omega) ?_
  exact EVM.Path.first (g:=3) (b:=⟨mode.start+26,68::recipient.val::s,m⟩)
    (by cases mode <;> rfl) (by simp [s];omega) (.refl _)

private theorem sizes (i : EVM.Input) (value : Nat) (peer recipient : Address)
    (xs : List Nat) (m : Bytes) (width : (mode.stack value peer recipient xs).length ≤ 1017) :
    let s := mode.stack value peer recipient xs
    EVM.Path code i ⟨mode.start+27,s,m⟩ 16
      ⟨mode.pc,peer.val::value::0::100::0::32::s,m⟩ := by
  let s := mode.stack value peer recipient xs
  refine EVM.Path.first (g:=3) (b:=⟨mode.start+29,32::s,m⟩)
    (by cases mode <;> rfl) (by simp [s];omega) ?_
  refine EVM.Path.first (g:=2) (b:=⟨mode.start+30,0::32::s,m⟩)
    (by cases mode <;> rfl) (by simp [s];omega) ?_
  refine EVM.Path.first (g:=3) (b:=⟨mode.start+32,100::0::32::s,m⟩)
    (by cases mode <;> rfl) (by simp [s];omega) ?_
  refine EVM.Path.first (g:=2) (b:=⟨mode.start+33,0::100::0::32::s,m⟩)
    (by cases mode <;> rfl) (by simp [s];omega) ?_
  refine EVM.Path.first (g:=3) (b:=⟨mode.start+34,value::0::100::0::32::s,m⟩)
    (by cases mode <;> rfl) (by simp [s];omega) ?_
  exact EVM.Path.first (g:=3) (b:=⟨mode.pc,peer.val::value::0::100::0::32::s,m⟩)
    (by cases mode <;> rfl) (by simp [s];omega) (.refl _)

theorem path (i : EVM.Input) (value : Nat) (peer recipient : Address)
    (xs : List Nat) (m : Bytes) (width : (mode.stack value peer recipient xs).length ≤ 1017) :
    let s := mode.stack value peer recipient xs
    EVM.Path code i ⟨mode.start,s,m⟩ (mode.cost i m)
      ⟨mode.pc,peer.val::value::0::100::0::32::s,mode.data i recipient ++ m.drop 100⟩ := by
  let s := mode.stack value peer recipient xs
  have beginPath : EVM.Path code i ⟨mode.start,s,m⟩ 1 ⟨mode.start+1,s,m⟩ :=
    EVM.Path.first (g:=1) (b:=⟨mode.start+1,s,m⟩)
      (by cases mode <;> rfl) (by simp [s];omega) (.refl _)
  have a := beginPath.trans (mode.head.run i m (by unfold s;omega))
  have b := a.trans (mode.second.run
    (appendWord (m:=m) (front:=mode.one i) (first_length _ _)) (by unfold s;omega))
  have c := b.trans (mode.recipientWord i value peer recipient xs _ width)
  have op : (code[mode.start+26]?.getD 0).toNat = 0x52 := by cases mode <;> rfl
  have d := c.trans (store op
    (appendWord (m:=m) (front:=mode.two i) (by simp [two,one])) (by omega))
  exact d.trans (mode.sizes i value peer recipient xs _ width)

end Mode
end Hence.Market.Peer
