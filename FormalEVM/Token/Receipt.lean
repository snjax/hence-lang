import FormalEVM.Token.Address
import FormalEVM.Token.Cells
import FormalEVM.Token.Metadata
import FormalEVM.Proof.Segments

namespace FormalEVM.Token
open EVM

/-- The set of logical keys whose representation must survive the execution.
    It can include keys first accessed later in the history. -/
abbrev Scope := Cell → Prop

def Represents (keys : Scope) (st : Storage.State) (s : DSL.State) : Prop :=
  ∀ k, keys k → k.Matches st s

def Apart (keys : Scope) (a : Cell) : Prop := ∀ k, keys k → k.Separate a

def eventTopic (name : String) := keccak (name ++ "(address,address,uint256)").toUTF8.toList

/-- The only two event shapes in the token interface. -/
inductive Trace (e : Storage.Env) (before : Storage.State) :
    List DSL.Effect → List Storage.Log → Prop where
  | none : Trace e before [] before.logs
  | event {name : String} {a b n : Nat}
      (declared : (⟨name,[.address,.address,.uint],[true,true,false]⟩ : DSL.Event) ∈
        DSL.Examples.TokenABI.events) :
      Trace e before [.log name [a,b,n]]
        (before.logs ++ [⟨e.self,[eventTopic name,a,b],write 32 n⟩])

inductive ErrorData : DSL.Failure → Bytes → Prop where
  | address {name : String} {a : Nat}
      (declared : (⟨name,[.address]⟩ : DSL.ErrorDef) ∈ DSL.Examples.TokenABI.errors) :
      ErrorData (.typed name [a]) (write 4 (methodID (name ++ "(address)")) ++ write 32 a)
  | amount {name : String} {a v n : Nat}
      (declared : (⟨name,[.address,.uint,.uint]⟩ : DSL.ErrorDef) ∈ DSL.Examples.TokenABI.errors) :
      ErrorData (.typed name [a,v,n])
        (write 4 (methodID (name ++ "(address,uint256,uint256)")) ++
          write 32 a ++ write 32 v ++ write 32 n)

inductive ReturnData : DSL.Ty → Nat → Bytes → Prop where
  | uint {v : Nat} (fits : v < 2^256) : ReturnData .uint v (write 32 v)
  | uint8 {v : Nat} (fits : v < 256) : ReturnData .uint8 v (write 32 v)
  | yes : ReturnData .bool 1 (write 32 1)
  | string (v : String) (fits : (abiString v).length ≤ 96) : ReturnData .string (DSL.packUTF8 v) (abiString v)

/-- An upper bound on raw writes, independent of the logical keys being
    tracked. Calldata which fails ABI decoding grants no write authority. -/
def Writable (i : Input) (e : Storage.Env) (k : Nat) : Prop :=
  (Decodes .transfer i ∧ (k = balanceSlot e.caller ∨ k = balanceSlot (arg i 4))) ∨
  (Decodes .approve i ∧ k = allowanceSlot e.caller (arg i 4)) ∨
  (Decodes .transferFrom i ∧ (k = balanceSlot (arg i 4) ∨ k = balanceSlot (arg i 36) ∨
    k = allowanceSlot (arg i 4) e.caller))

def Preserves (i : Input) (e : Storage.Env) (entry post : Storage.State) : Prop :=
  ∀ k, ¬ Writable i e k → post.current k = entry.current k

theorem Preserves.store {i : Input} {e : Storage.Env} {entry st : Storage.State}
    {k : Nat} (h : Preserves i e entry st) (write : Writable i e k) (v : Nat) :
    Preserves i e entry (st.store e k v) := by
  intro x outside
  exact (Storage.State.store_other st e (k := k) (x := x) (v := v) (fun eq => outside (eq.symm ▸ write))).trans (h x outside)

/-- A single cost, threshold and post-state work simultaneously for all gas
    budgets. The exceptional case is reserved for static-context violations.
    All other errors must carry exactly the declared ABI payload. -/
inductive ReceiptFor (image : Bytes) (keys : Scope) (ty : DSL.Ty) (i : Input) (e : Storage.Env)
    (entry : Storage.State) (s : DSL.State) : DSL.Outcome → DSL.State → Prop where
  | commit {v : Nat} {trace : List DSL.Effect} {next : DSL.State}
      {data : Bytes} {post : Storage.State} {cost need : Nat}
      (encoded : ReturnData ty v data) (logs : Trace e entry trace post.logs)
      (rep : Represents keys post next) (keeps : Preserves i e entry post) (enough : cost ≤ need)
      (run : ∀ gas, Storage.run image i e gas entry = if gas < need then (.exception,entry)
        else (.done false data (gas-cost), post)) :
      ReceiptFor image keys ty i e entry s ⟨.success v,trace⟩ next
  | revert {failure : DSL.Failure} {data : Bytes} {cost need : Nat}
      (wire : ErrorData failure data) (enough : cost ≤ need)
      (run : ∀ gas, Storage.run image i e gas entry = if gas < need then (.exception,entry)
        else (.done true data (gas-cost), entry)) :
      ReceiptFor image keys ty i e entry s ⟨.failure failure,[]⟩ s
  | readonly (static : e.static = true)
      (run : ∀ gas, Storage.run image i e gas entry = (.exception,entry)) :
      ReceiptFor image keys ty i e entry s ⟨.failure .staticViolation,[]⟩ s

abbrev Receipt := ReceiptFor code

theorem Receipt.ofRevert {keys : Scope} {ty : DSL.Ty} {i : Input} {e : Storage.Env}
    {entry st : Storage.State} {s : DSL.State} {reason : DSL.Failure} {data : Bytes}
    {cost need : Nat} {last : Frame}
    (p : Storage.Path code i e {} entry cost need last st)
    (halt : Storage.step code i e last st = .halt 0 true data)
    (wire : ErrorData reason data) :
    Receipt keys ty i e entry s ⟨.failure reason,[]⟩ s := by
  refine .revert (cost := cost) (need := need) wire p.cost_le_need ?_
  intro gas
  rw [Storage.finish p halt, Nat.add_zero, Nat.max_eq_left p.cost_le_need]
  rfl

end FormalEVM.Token
