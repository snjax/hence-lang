import FormalEVM.Token.Scope
import FormalEVM.Token.Fixed

namespace FormalEVM.Token
open EVM

variable {image : Bytes} {keys : Scope} {st : Storage.State} {s : DSL.State}
  {i : Input} {e : Storage.Env} {next : DSL.State}

theorem ReturnData.bounded {ty v data} (h : ReturnData ty v data) : data.length ≤ 96 := by
  cases h with
  | string _ small => exact small
  | _ => simp

theorem ErrorData.bounded {reason data} (h : ErrorData reason data) : data.length ≤ 100 := by
  cases h <;> simp

theorem ReceiptFor.preserves {ty : DSL.Ty} {out : DSL.Outcome}
    (receipt : ReceiptFor image keys ty i e st s out next) (gas : Nat) :
    Preserves i e st (Storage.run image i e gas st).2 := by
  cases receipt with
  | commit _ _ _ keeps _ run =>
    rw [run]
    split
    · exact fun _ _ => rfl
    · exact keeps
  | revert _ _ run =>
    rw [run]
    split <;> exact fun _ _ => rfl
  | readonly _ run =>
    rw [run]
    exact fun _ _ => rfl

theorem Fixed.Runtime.preserves {spec : DSL.Contract} (cert : Fixed.Runtime spec image)
    (valid : Fixed.Reachable spec s) (sender : e.caller < 2^160)
    (rep : Represents keys st s) (layout : ∀ m, Decodes m i → Covers keys i e m)
    (gas : Nat) : Preserves i e st (Storage.run image i e gas st).2 := by
  rcases cert keys i e st s valid sender rep layout with ⟨_,_,bad⟩ | ⟨_,_,_,_,_,_,receipt⟩
  · rw [bad]
    exact fun _ _ => rfl
  · exact receipt.preserves gas

theorem Explains.frame {a : Message} (h : Explains image keys a st s next) :
    Preserves a.input a.env st (a.eval image st).2 := by
  cases h with
  | rejected _ path =>
    obtain ⟨_,run⟩ := path
    rw [Message.eval,run]
    exact fun _ _ => rfl
  | decoded _ _ _ receipt => exact receipt.preserves a.gas

/-- An upgrade controller only needs disjointness for the touched keys of
    this history. The frame theorem does not assume Keccak is injective. -/
theorem Message.writable {a : Message} {k : Nat} (h : Writable a.input a.env k) :
    ∃ c ∈ a.touched, k = c.slot := by
  rcases h with ⟨ok,eq⟩ | ⟨ok,eq⟩ | ⟨ok,eq⟩ <;> rw [a.touched_valid ok] <;> simp only [footprint]
  · rcases eq with h | h
    · exact ⟨.balance a.env.caller,.head _,h⟩
    · exact ⟨.balance (arg a.input 4),.tail _ (.head _),h⟩
  · exact ⟨.allowance a.env.caller (arg a.input 4),.head _,eq⟩
  · rcases eq with h | h | h
    · exact ⟨.balance (arg a.input 4),.head _,h⟩
    · exact ⟨.balance (arg a.input 36),.tail _ (.head _),h⟩
    · exact ⟨.allowance (arg a.input 4) a.env.caller,.tail _ (.tail _ (.head _)),h⟩

theorem History.reserved {calls : List Boundary} {results : List Storage.Outcome}
    (h : History image keys calls st s results) (k : Nat)
    (apart : ∀ b ∈ calls, ∀ c ∈ b.message.touched, k ≠ c.slot) :
    ∀ r ∈ results, r.2.current k = st.current k := by
  induction h with
  | nil => simp
  | @cons st s next b bs results step _ _ ih =>
    have one : (b.message.eval image (b.enter st)).2.current k = st.current k := by
      apply step.frame k
      intro w
      obtain ⟨c,hc,eq⟩ := Message.writable w
      exact apart b (.head _) c hc eq
    intro r hr
    rcases List.mem_cons.mp hr with rfl | tail
    · exact one
    · exact (ih (fun a ha => apart a (.tail _ ha)) r tail).trans one

end FormalEVM.Token
