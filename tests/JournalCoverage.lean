import Hence.IR.Auto.Batch.JournalCoverage

open Hence Hence.IR.Auto.Batch Hence.IR.Auto.Batch.JournalCoverage
def empty := Proof.Bundle.result { state := {}, balance := fun _ => 0, nonce := fun _ => 0 } []
def entered : World.Execution.State := { empty with ledger.code := fun _ => [0] }
def f : World.Frame := ⟨211,211,322,0,[0xaa,0,0,1],50000,false⟩
def done : World.Execution.Outcome := ⟨entered,.returned [],1,[]⟩
def child : FrameReplay.Node := .frame entered f done [] {}
def parent (exit : World.Exit) : FrameReplay.Node :=
  .frame entered {f with owner:=322,codeAt:=322} {done with exit} [(.call 0,child)] {}
def test (keep : Bool) (exit : World.Exit) (root : World.Exit) : List Nat :=
  missing [0xaa000001,payment] (hits [211] [0] [⟨entered,{f with data := [],value := 1},
    ⟨{done with exit := root},[(.call 0,parent exit)],{}⟩,keep,[]⟩])
#guard test true (.returned []) (.returned []) == []
#guard test false (.returned []) (.returned []) == [0xaa000001,payment]
#guard test true (.reverted []) (.returned []) == [0xaa000001]
#guard test true (.returned []) .exception == [0xaa000001,payment]
#guard hit [211] [0] entered {f with data := [0xaa]} == []
#guard hit [211] [0] entered {f with data := []} == []
#guard hit [211] [0] entered {f with codeAt := 322} == []
#guard hit [211] [1] entered f == []
#guard descendants [211] [0] 1 (.delegateCall,child) == []
#guard descendants [211] [0] 1 (.call 0,child) == [(211,0xaa000001)]
