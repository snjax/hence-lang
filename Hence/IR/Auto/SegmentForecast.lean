import Hence.IR.WordReturn
import Hence.World.ExecutionStorage
import Hence.World.Gate

/-! Executable receipts from certified straight segments. A generated table
    provides the successor frame, state and exact gas data of each segment.
    Its proof fields are erased. A missing row or exhausted segment bound
    declines a forecast and cannot be confused with a failed execution. -/
namespace Hence.IR.Auto.Segment
open EVM

/-- Keep the word arguments for the next segment, including the two
    scratch words used for mapping keys. -/
inductive Scratch
 | empty
 | one (a : Nat)
 | pair (a b : Nat)
def Scratch.bytes : Scratch → EVM.Bytes
 | .empty => []
 | .one a => write 32 a
 | .pair a b => write 32 a ++ write 32 b

variable {m tail : Bytes} {x len fee : Nat}
variable {c : Bytes} {i : Input} {e : Storage.Env} {a b : Frame} {s t : Storage.State}
  {cost need gas pc : Nat} {xs : List Nat}

/-- Every step retains both gas charged and minimum gas required.
    These differ for a low-cost SSTORE protected by the stipend rule. -/
inductive Cut (c : Bytes) (i : Input) (e : Storage.Env) (a : Frame) (s : Storage.State)
  | more {cost need pc : Nat} {xs : List Nat} {t : Storage.State}
       (m : Scratch) (h : Storage.Path c i e a s cost need ⟨pc,xs,m.bytes⟩ t)
  | finish {cost need fee : Nat} {b : Frame} {t : Storage.State} {r : Bool} {d : Bytes}
       (h : Storage.Path c i e a s cost need b t) (stop : Storage.step c i e b t = .halt fee r d)
  | fail (stop : Storage.step c i e a s = .exception)

abbrev Table (c : Bytes) := ∀ (i : Input) (e : Storage.Env) (s : Storage.State)
    (pc : Nat) (xs : List Nat) (m : Scratch), Option (Cut c i e ⟨pc,xs,m.bytes⟩ s)

structure Receipt (c : Bytes) (i : Input) (e : Storage.Env) (a : Frame) (s : Storage.State) (gas : Nat) where
  out : Storage.Outcome
  path : Storage.drive c i e s (gas + 1) gas a s = out
  supported : out.1 ≠ .unsupported

def drive (table : Table c) (gas : Nat) (n : Nat)
    {i : Input} {e : Storage.Env} {a : Frame} {s t : Storage.State} {cost need pc : Nat}
    {xs : List Nat} (m : Scratch) (p : Storage.Path c i e a s cost need ⟨pc,xs,m.bytes⟩ t) :
    Option (Receipt c i e a s gas) :=
  match n with
  | 0 => none
  | k + 1 => match table i e t pc xs m with
    | none => none
    | some (.more m h) => drive table gas k m (p.trans h)
    | some (.finish h stop) =>
      some ⟨_, (p.trans h).terminal stop (Nat.lt_succ_self _), by split <;> simp⟩
    | some (.fail stop) =>
      some ⟨(.exception,s), ReachedFrom.fail ⟨_,_,p, Nat.le_refl _⟩ stop gas, by simp⟩


def Cut.pair {x y : Nat} (p : Storage.Plain c i e a s cost
    ⟨pc,xs,write 32 x ++ write 32 y⟩ t) : Cut c i e a s := .more (.pair x y) p

def Cut.one {x : Nat} (p : Storage.Plain c i e a s cost
    ⟨pc,xs,write 32 x⟩ t) : Cut c i e a s := .more (.one x) p

def load {key : Nat} {m : Scratch} (op : (c[pc]?.getD 0).toNat = 0x54) :
    Option (Cut c i e ⟨pc,key::xs,m.bytes⟩ s) :=
  if small : xs.length < 1024 then some (.more m (Storage.loadStep op small)) else none

def store {key v : Nat} {m : Scratch} (op : (c[pc]?.getD 0).toNat = 0x55) :
    Option (Cut c i e ⟨pc,key::v::xs,m.bytes⟩ s) :=
  if rw : e.static = false then
    if small : xs.length ≤ 1024 then some (.more m (Storage.writeStep op rw small)) else none
  else some (.fail (Storage.staticWrite op (by cases val : e.static <;> simp_all)))

def abort (ok : Region.reject c pc = true) : Option (Cut c i e ⟨pc,xs,m⟩ s) :=
  if small : xs.length ≤ 1022 then
    let q := ReachedFrom.abortPath (i := i) (e := e) (t := s) (m := m) ok small
    some (.finish q.1 q.2)
  else none

def answer (mark : (c[pc]?.getD 0).toNat = 0x5b) (ok : wordReturn c (pc+1) = true)
    (size : m.length = len) (price : 3 + (memCost 32 - memCost len) = fee)
    (shape : put m 0 (write 32 x) = write 32 x ++ tail) : Cut c i e ⟨pc,[x],m⟩ s :=
  let pre : Path c i ⟨pc,[x],m⟩ 1 ⟨pc+1,[x],m⟩ := .cons (by simp only [step,mark]) (by simp) (.refl _)
  let q := replyPath (i := i) (e := e) (t := s) ok size price shape
  .finish (Storage.join (.ofPure pre) q.1) q.2

def emit {tag a b n : Nat} (ok : IR.logTrue c pc = true) :
    Option (Cut c i e ⟨pc,[tag,a,b],write 32 n ++ tail⟩ s) :=
  if rw : e.static = false then
    let q := logTruePath (i := i) (e := e) (t := s) (tag := tag) (a := a) (b := b)
      (n := n) (tail := tail) ok rw
    some (.finish q.1 q.2)
  else none

def emitOne {tag a b n : Nat} (ok : IR.logTrue c pc = true) :
    Option (Cut c i e ⟨pc,[tag,a,b],write 32 n⟩ s) :=
  (List.append_nil (write 32 n)) ▸ emit (n := n) (tail := []) ok

end Hence.IR.Auto.Segment

namespace Hence.IR.Auto.Segment
open World World.Execution
attribute [local irreducible] run project

abbrev Body (c : EVM.Bytes) := ∀ (i : EVM.Input) (e : EVM.Storage.Env) (s : EVM.Storage.State) (g : Nat),
  Option (Receipt c i e ⟨5,[],[]⟩ s g)

/-- Models the common transient lock before a local body. -/
def gated {c : EVM.Bytes} (body : Body c) (j : State) (f : Frame) : Option (Option Outcome) :=
  if j.ledger.state.transient f.owner 0 = 0 then
    if f.gas < 115 then some (some ⟨j,.exception,0,[]⟩)
    else (body (Pure.input f) (World.Execution.context j f) (project j f.owner) (f.gas-115)).map
      fun bill => observe j f.owner bill.out
  else some (some (Gate.refusal j f.gas))

theorem correct {c : EVM.Bytes} {d : Nat} {j : State} {f : Frame} {r : Option Outcome}
    {body : Body c} (installed : Gate.Installed c d)
    (img : j.ledger.code f.codeAt = c) (native : World.Calls.precompile f.codeAt = false)
    (hit : gated body j f = some r) : run j f = r := by
  subst c
  unfold gated at hit
  split at hit
  next free =>
    rw [installed.run_open native free]
    split at hit
    next low => rw [ite_eq_left low]; exact Option.some.inj hit
    next high =>
      rw [ite_eq_right high]
      obtain ⟨b,_,rfl⟩ := Option.map_eq_some_iff.mp hit
      exact eval_storage_at (j := j) (f := f) b.path b.supported
  next busy => exact (installed.run_locked native busy).trans (Option.some.inj hit)
end Hence.IR.Auto.Segment
