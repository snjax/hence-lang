import FormalEVM.Token.Dispatch
import FormalEVM.Proof.Constant
import FormalEVM.EVM.Storage
import FormalEVM.DSL.Examples.TokenComplete

namespace FormalEVM.Token
open EVM
open DSL.Examples.Token (Query)
set_option maxRecDepth 12000
set_option maxHeartbeats 1500000

/-- ABI string return with offset, byte length and padding to the next word. -/
def abiString (s : String) : Bytes :=
  let bs := s.toUTF8.data.toList
  write 32 32 ++ write 32 bs.length ++ bs ++ List.replicate (32*words bs.length-bs.length) 0

inductive Metadata where
  | name | symbol | decimals | totalSupply

namespace Metadata

def methodTag : Metadata → Method
  | .name => .name
  | .symbol => .symbol
  | .decimals => .decimals
  | .totalSupply => .totalSupply

def query : Metadata → Query
  | .name => .name
  | .symbol => .symbol
  | .decimals => .decimals
  | .totalSupply => .totalSupply

def result : Metadata → String ⊕ Nat
  | .name => .inl "Formal Token"
  | .symbol => .inl "FMT"
  | .decimals => .inr 18
  | .totalSupply => .inr (10^24)

def wire (a : Metadata) : Bytes := a.result.elim abiString (write 32)
def value (a : Metadata) : Nat := a.result.elim DSL.packUTF8 id

def cost : Metadata → Nat
  | .name | .symbol => 46
  | .decimals | .totalSupply => 16

theorem body (a : Metadata) :
    constant code 16 0 ⟨(header a.methodTag).body,[],[]⟩ =
      some ⟨a.cost,false,a.wire⟩ := by
  cases a <;> decide +kernel

theorem binding (a : Metadata) (s : DSL.State) :
    method a.methodTag = a.query.method ∧ a.query.args = [] ∧ a.query.value s = a.value := by
  cases a <;> exact ⟨rfl,rfl,rfl⟩

/-- One result determines both the outcome in the declarative language and
    the bytes returned by the deployed image including all gas budgets. -/
theorem certified (a : Metadata) {i : Input} (ok : Accepts a.methodTag i)
    (e : Storage.Env) (st : Storage.State) (s : DSL.State)
    (valid : DSL.Examples.Token.Reachable s) (caller : e.caller < 2^160) :
    (∀ out next, DSL.Examples.Token.admits (method a.methodTag).name
        {args := [],sender := e.caller,read := s,static := e.static} [] out next ↔
      out = {result := .success a.value} ∧ next = s) ∧
    ∀ gas, Storage.run code i e gas st =
      ((Bill.mk (fee a.methodTag + a.cost) false a.wire).settle gas, st) := by
  constructor
  · intro out next
    obtain ⟨_,args,v⟩ := a.binding s
    have name : (method a.methodTag).name = a.query.methodName := by cases a <;> rfl
    rw [name,← args,← v]
    exact DSL.Examples.Token.query_iff _ valid.valid.1 valid.valid.2 caller
  · intro gas
    have h := ((dispatched ok).returns (constant_returns a.body i)).run gas
    rw [Storage.run_ofPure,h]
    rw [h,Bill.settle]
    split <;> nofun

end Metadata
end FormalEVM.Token
