import Hence.Theory
import Hence.Core.Refute.Saga

/-! **Common histories that the chain has, and that theorems about several contracts must not leave out.**

A contract that waits for a static call can be asked for a view meanwhile. If this history were missing, `never_answers` could be proved, and it is
false on the chain. So the history stands here as data, and `Saga.good` accepts it. -/
open Hence.Core Hence.Core.Refute

hence_import Counter from "core/theorems/looking/Counter.hence"
hence_import Reader from "core/theorems/looking/Reader.hence"
hence_together Both with counter : Counter, reader : Reader

def asked (name : String) : Spec.Signature := {name := name, inputs := [], outputs := [{ty := .uint, wire := .uint 256}], view := true}
def born (self : Nat) (first : Spec.Store) (args : List Nat) : Story := {creator := {sender := 9, self := self}, args := args, first := first, entries := []}

def shows (number : Nat) : Spec.Store := [(("reader",[]),2),(("number",[]),number)]
def reads : Spec.Store := [(("counter",[]),1)]
def value (answer : Nat) (after : Spec.Store := shows 0) : Step :=
  {ctx := {sender := 2, self := 1}, input := .method "value()" [], store := shows 0, after := after, values := [answer]}
def next (answer : Nat) : Step :=
  {ctx := {sender := 1, self := 2}, input := .method "next()" [], store := reads, after := reads, values := [answer+1],
   calls := [⟨.call 1 0 (asked "value") [] .abi,none,.returned [answer],reads⟩]}
def shown (answer : Nat) : Step :=
  {ctx := {sender := 9, self := 1}, input := .method "shown()" [], store := shows 0, after := shows 0, values := [answer+1],
   calls := [⟨.call 2 0 (asked "next") [] .abi,none,.returned [answer+1],shows 0⟩]}
def looking (answer : Nat) (inner : Scene := .step 0 (value answer) .nil .nil) : Saga :=
  {births := [born 1 (shows 0) [2],born 2 reads [1]], scene := .step 0 (shown answer) (.step 1 (next answer) inner .nil) .nil}

theorem looking_good : (looking 0).good Both.specs = true := by native_decide
/-- **`shown()` answers 1**, and all three calls stand in the history. So `never_answers` is false, and "nobody ever calls `value()`" too. -/
theorem answers : ∃ h : Both, h.calls.map (fun d => (d.2.method,d.2.result.values)) = [("value",[0]),("next",[1]),("shown",[1])] :=
  ⟨(looking 0).together looking_good,by native_decide⟩

/-- The view answers from the state in which the contract waits, and the reader needs it for its answer. -/
example : (looking 1).good Both.specs = false := by native_decide
example : (looking 0 .nil).good Both.specs = false := by native_decide
