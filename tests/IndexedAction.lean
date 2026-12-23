import Hence.DSL.Fixed.Projection
open Hence.DSL.Fixed
namespace IxTier
-- A deliberately different ABI with one checked key and one quantity.
def schema : List (Projection (Nat × Nat)) :=
  [⟨"frozen",.bool, fun _ => false, none⟩, ⟨"size",.uint,Prod.fst,none⟩]
def arrays : List (Projection.Indexed (Nat × Nat)) :=
  [⟨"stock",.uint,2,fun s i => if i == 0 then s.1 else s.2⟩,
   ⟨"ids",.address,2,fun _ i => i⟩]
def slots : Projection.Actions (Nat × Nat) where
  column := "stock"
  put := fun s i n => if i == 0 then (n,s.2) else (s.1,n)
  disabled := "frozen"
  values := []
  calls := [⟨"split", [.amount], .pair, fun _ _ n =>
    show Flow (Nat × Nat) from pure (n/2, n-n/2)⟩]

def valid (config : Projection.Actions (Nat × Nat)) :=
  (Projection.resolve schema [] [] ["}"] arrays (actions := some config)).toOption.isSome
#guard valid {slots with values := ["size"]}
#guard !valid {slots with column := "ids"}
#guard !valid {slots with column := "missing"}
#guard !valid {slots with disabled := "size"}
#guard !valid {slots with values := ["frozen"]}
#guard !valid {slots with values := ["size","size"]}
#guard !valid {slots with calls := slots.calls ++ slots.calls}
#guard !valid {slots with calls := slots.calls.map fun f => {f with name := "size"}}

def go (source : String) (a : List Nat) (columns := arrays) (fields := schema) (ops := slots) := do
  let tokens ← (Hence.DSL.Source.tokenize (source.toUTF8.data.toList.map UInt8.toNat)).toOption
  let event : Event := ⟨"Release",[(.scalar .address,true),(.scalar .uint,false)]⟩
  let ext ← (Projection.resolve fields [] [event] tokens columns
    (policy := some ⟨[], Hence.DSL.Checked.add, []⟩) (actions := some ops)).toOption
  let [m] := ext.methods | none
  match m.admit (2,8) ⟨9,10,1⟩ a with
  | .done r => some (r.state,r.logs.map Log.values)
  | _ => none

def exampleSource := "external release(q: UInt, key: Int@int128) {
  require frozen == false
  let (first, second) = split(q)
  stock[key] -= second
  emit Release(msg.sender, first)
} }"

#guard go exampleSource [5,1] == some ((2,5),[[9,2]])
#guard go exampleSource [5,0] == none
#guard go exampleSource [0,0] == some ((2,8),[[9,0]])
#guard go (exampleSource.replace "-=" "+=") [5,0] == some ((5,8),[[9,2]])
#guard go (exampleSource.replace "split(q)" "split(key)") [5,1] == none
#guard go (exampleSource.replace "first)" "second)") [5,1] == some ((2,5),[[9,3]])
#guard go (exampleSource.replace "second\n" "second + first\n") [5,1] == some ((2,3),[[9,2]])
#guard go (exampleSource.replace "-= second" "= second + q") [2^256-1,1] == none
#guard go exampleSource [5,1] (arrays.map fun v => {v with length := 1}) == none
#guard go exampleSource [5,1] arrays [⟨"frozen",.bool,fun _ => true,none⟩] == none
#guard go (exampleSource.replace "split" "if") [5,1] arrays schema
  {slots with calls := slots.calls.map fun f => {f with name := "if"}} == none

-- The result of split(4) meets an inclusive minimum, while split(5)
-- also meets the strict one. Keys cannot become amounts through a guard.
def guarded (test : String) := exampleSource.replace "stock[key]"
  ("require " ++ test ++ " else \"small\"\n stock[key]")
#guard go (guarded "second >= first") [4,1] == some ((2,6),[[9,2]])
#guard go (guarded "second > first") [4,1] == none
#guard go (guarded "second > first") [5,1] == some ((2,5),[[9,2]])
#guard go (guarded "second == first") [4,1] == none
#guard go (guarded "second > key") [5,1] == none
end IxTier
