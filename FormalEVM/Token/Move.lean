import FormalEVM.Token.Receipt
import FormalEVM.Token.MovePaths
import FormalEVM.Token.AddressErrors
import FormalEVM.Token.Insufficient
import FormalEVM.Token.Log

namespace FormalEVM.Token.Move
open EVM
open DSL.Examples.Token (bal)
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000

def Shaped (m : Bytes) : Prop := m = [] ∨ ∃ x y, m = write 32 x ++ write 32 y

theorem Shaped.small {m : Bytes} (h : Shaped m) : m.length ≤ 64 := by
  rcases h with rfl | ⟨x,y,rfl⟩ <;> simp

variable {i : Input} {e : Storage.Env} {entry st : Storage.State} {keys : Scope}
  {s mid : DSL.State} {cost need n src dst : Nat} {m : Bytes}

theorem topic : read 32 (code.drop 659) = eventTopic "Transfer" := by decide +kernel

theorem prepare (i : Input) (e : Storage.Env) (st : Storage.State)
    (n src dst : Nat) (mem : Shaped m) :
    ∃ g tail, Storage.Plain code i e ⟨655,[n,src,dst],m⟩ st g
      ⟨575,[eventTopic "Transfer",src,dst],write 32 n ++ tail⟩ st := by
  rw [← topic]
  rcases mem with rfl | ⟨x,y,rfl⟩
  · refine ⟨23,[],?_⟩
    rw [List.append_nil]
    exact emitEmpty i e st n src dst
  · exact ⟨_,_,emitFull i e st n src dst x y⟩

/-- Last shared part of transfer and transferFrom. An attempted LOG3
    in static mode is exceptional even if both SSTOREs were omitted. -/
def Paid (keys : Scope) (i : Input) (e : Storage.Env) (entry : Storage.State)
    (s mid : DSL.State) (src dst n : Nat) :=
  if e.static then Receipt keys .bool i e entry s ⟨.failure .staticViolation,[]⟩ s
  else Receipt keys .bool i e entry s ⟨.success 1,[.log "Transfer" [src,dst,n]]⟩
    (DSL.move mid (bal src) (bal dst) n)

theorem emit
    (p : Storage.Path code i e {} entry cost need ⟨655,[n,src,dst],m⟩ st)
    (mem : Shaped m) (logs : st.logs = entry.logs)
    (keeps : Preserves i e entry st)
    (rep : Represents keys st (DSL.move mid (bal src) (bal dst) n)) :
    Paid keys i e entry s mid src dst n := by
  obtain ⟨_,tail,q⟩ := prepare i e st n src dst mem
  have ready := p.trans q
  unfold Paid
  cases ro : e.static with
  | true =>
    exact .readonly ro (logStatic i e st _ _ _ _ tail ro ready)
  | false =>
    have done := ready.trans (logPath i e st _ _ _ _ tail ro)
    refine ReceiptFor.commit (post := logged st e (eventTopic "Transfer") src dst n)
      .yes ?_ rep keeps done.cost_le_need ?_
    · simp only [logged,logs]
      exact .event (by decide)
    · intro gas
      rw [Storage.finish done (logHalt i e _ tail), Nat.add_zero, Nat.max_eq_left done.cost_le_need]
      rfl

theorem keyPath (i : Input) (e : Storage.Env) (st : Storage.State)
    (n src dst : Nat) (mem : Shaped m) :
    ∃ g, Storage.Plain code i e ⟨611,[n,src,dst],m⟩ st g
      ⟨623,[balanceSlot src,balanceSlot src,n,src,dst],write 32 src ++ write 32 0⟩ st := by
  rcases mem with rfl | ⟨x,y,rfl⟩
  · exact ⟨_,keyEmpty i e st n src dst⟩
  · exact ⟨_,keyFull i e st n src dst x y⟩

theorem pay
    (p : Storage.Path code i e {} entry cost need
      ⟨637,[st.current (balanceSlot src),balanceSlot src,n,src,dst],write 32 src ++ write 32 0⟩ st)
    (logs : st.logs = entry.logs)
    (keeps : Preserves i e entry st)
    (debits : Writable i e (balanceSlot src)) (credits : Writable i e (balanceSlot dst))
    (written : Represents keys (Cell.moveWords st e src dst n) (DSL.move mid (bal src) (bal dst) n)) :
    Paid keys i e entry s mid src dst n := by
  let a := balanceSlot src
  let b := balanceSlot dst
  let debitWord := (st.current a + modulus - n) % modulus
  let u := st.store e a debitWord
  have debitPath := p.trans (debit i e st _ _ _ _ _ _)
  cases ro : e.static with
  | true =>
    unfold Paid
    rw [ro]
    exact .readonly ro (Storage.fail debitPath (Storage.staticWrite rfl ro))
  | false =>
    have debitStore := debitPath.trans (Storage.writeStep rfl ro (by simp))
    have key := debitStore.trans (destKey i e u n src dst)
    have load := key.trans (Storage.loadStep rfl (by simp))
    have add := load.trans (credit i e (u.touch b) (u.current b) b n src dst _)
    have store := add.trans (Storage.writeStep rfl ro (by simp))
    apply emit store (.inr ⟨dst,0,rfl⟩) logs
    · intro k outside
      change (u.store e b ((n + u.current b) % modulus)).current k = _
      exact (keeps.store debits debitWord).store credits ((n + u.current b) % modulus) k outside
    intro k hk
    change (u.store e b ((n + u.current b) % modulus)).current k.slot = _
    rw [Nat.add_comm n]
    exact written k hk

end FormalEVM.Token.Move
