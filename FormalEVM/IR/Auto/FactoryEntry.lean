import FormalEVM.DSL.AtomicFactory
import FormalEVM.IR.Region.Entry
import FormalEVM.Proof.Arithmetic
import FormalEVM.Proof.Steps
import FormalEVM.World.LocalCreatePath
import FormalEVM.IR.Auto.ReadWord

/-! The public entry theorem is independent of a proposed router layout,
    instruction sequence or gas table. Invalid inputs must execute a concrete
    empty REVERT (or run out of gas) before any stateful instruction. -/
namespace FormalEVM.IR.Auto.FactoryEntry
open DSL.AtomicFactory EVM

def nonzero : Option Operation → Option Operation
  | some (.create t) => if t = 0 then none else some (.create t)
  | op => op

def route (cfg : Config) (i : Input) := nonzero (decode cfg i.data i.value)

def token (i : Input) := read 32 (i.data.drop 4)
def tag (i : Input) := read 4 i.data

private theorem unpack (v n t sig get create : Nat) (ok : Bool) (good : ok = true) :
    nonzero (if v = 0 ∧ 36 ≤ n ∧ decide (t < 2^160) ∧ ok then
      if sig = get then some (.lookup t)
      else if sig = create then some (.create t) else none
    else none) =
    if v = 0 ∧ 36 ≤ n ∧ t < 2^160 then
      if sig = get then some (.lookup t)
      else if sig = create ∧ t ≠ 0 then some (.create t) else none
    else none := by
  simp only [good, decide_eq_true_eq, and_true]
  grind [nonzero]

def choose (get make v n t sig : Nat) : Option Operation :=
  if v = 0 ∧ 36 ≤ n ∧ t < 2^160 then
    if sig = get then some (.lookup t)
    else if sig = make ∧ t ≠ 0 then some (.create t) else none
  else none

theorem classify {cfg : Config} (ok : valid cfg = true) (i : Input) :
    route cfg i =
    choose (DSL.AtomicFactory.selector cfg.lookupABI) (DSL.AtomicFactory.selector cfg.createABI)
      i.value i.data.length (token i) (tag i) := by
  exact unpack i.value i.data.length (token i) (tag i) (DSL.AtomicFactory.selector cfg.lookupABI)
    (DSL.AtomicFactory.selector cfg.createABI) (valid cfg) ok

theorem narrow (x : Nat) : (x >>> 160) = 0 ↔ x < 2^160 := by
  rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_zero_iff_lt (by decide)]

structure Site where
  pc : Nat
  cost : Nat

def atLoad (code : Bytes) (i : Input) (site : Site) (stack : List Nat) : Prop :=
  Path code i {} site.cost ⟨site.pc,stack,[]⟩ ∧ (code[site.pc]?.getD 0).toNat = 0x54

def denied (code : Bytes) (i : Input) : Prop :=
  ∃ cost a, Path code i {} cost a ∧ step code i a = .halt 0 true []

def Matches (cfg : Config) (code : Bytes) (get make : Site) (i : Input) : Prop :=
  match route cfg i with
  | none => denied code i
  | some (.lookup t) => atLoad code i get [t]
  | some (.create t) => atLoad code i make [t,t]

def Dispatch (cfg : Config) (code : Bytes) (get make : Site) : Prop :=
  valid cfg = true ∧ ∀ i, Matches cfg code get make i

open World.Execution

def Rejects (cfg : Config) (code : Bytes) : Prop :=
  ∀ (j : State) (f : World.Frame), j.ledger.code f.codeAt = code →
    World.Calls.precompile f.codeAt = false → route cfg (World.Pure.input f) = none →
    ∃ cost, LocalCreate.run j f = some (if f.gas < cost then ⟨j,.exception,0,[]⟩
      else ⟨j,.reverted [],f.gas-cost,[]⟩)

theorem Dispatch.rejects {cfg : Config} {code : Bytes} {get make : Site} (h : Dispatch cfg code get make) :
    Rejects cfg code := by
  intro j f img ordinary invalid
  have path := h.2 (World.Pure.input f)
  rw [Matches, invalid] at path
  obtain ⟨cost,_,p,stop⟩ := path
  exact ⟨cost,LocalCreate.run_revert p stop img ordinary⟩

/-- The registry is read from the storage context of this call. The account
    whose bytes were selected may differ from the storage owner. -/
def book (j : State) (f : World.Frame) : Registry := j.ledger.state.current f.owner

def Lookup (cfg : Config) (code : Bytes) (base : Nat) : Prop :=
  ∀ (j : State) (f : World.Frame) (key : Nat), j.ledger.code f.codeAt = code →
    World.Calls.precompile f.codeAt = false →
    decode cfg (World.Pure.input f).data (World.Pure.input f).value = some (.lookup key) →
    transition cfg (book j f) (World.Pure.input f).data (World.Pure.input f).value [] =
      some (book j f, reply (book j f key)) ∧
    LocalCreate.run j f = some (ReadWord.result j f key base) ∧
    (ReadWord.result j f key base).pending.ledger = j.ledger

theorem Dispatch.lookup {cfg : Config} {code : Bytes} {get make : Site} {base : Nat}
    (h : Dispatch cfg code get make) (body : ReadWord.checked code get.pc = true)
    (price : get.cost + ReadWord.fee code get.pc = base) :
    Lookup cfg code base := by
  intro j f key img ordinary call
  have path := h.2 (World.Pure.input f)
  rw [Matches, route, call] at path
  refine ⟨?_,?_,ReadWord.ledger ..⟩
  · rw [transition, call]
    rfl
  · rw [← price]
    exact ReadWord.run path.1 body img ordinary

end FormalEVM.IR.Auto.FactoryEntry
