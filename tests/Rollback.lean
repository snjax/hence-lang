import FormalEVM.IR.Auto.Rollback

open FormalEVM World World.Calls World.Execution IR.Auto.Rollback

#print axioms ofRun
#print axioms tree
#print axioms afterChild

example {j f o} (h : run j f = some o) (bad : o.exit.success = false) :
    o.pending.ledger.state.logs = j.ledger.state.logs ∧
    o.pending.ledger.state.transient = j.ledger.state.transient := by
  rw [(ofRun h bad).pending]
  exact ⟨rfl, rfl⟩

example {j f o} (h : run j f = some o) :
    ∃ vs : List Visit, o.observed = ([] : List Observation) ++ vs.map Visit.observation ∧
      ∀ v ∈ vs, Visit.Checked OnFailure v := (tree h).2.observations

-- Touch transient and persistent slot zero, then append a log.
private def writes : Bytes := [0x60,49,0x5f,0x5d,0x60,50,0x5f,0x55,0x5f,0x5f,0xa0]
private def reject : Bytes := [0x60,42,0x5f,0x52,0x60,1,0x60,31,0xfd]
-- CALL address 21, copy one byte of return data and drop the success bit.
private def pay (amount : UInt8) : Bytes :=
  [0x60,1,0x5f,0x5f,0x5f,0x60,amount,0x60,21,0x61,0x8f,0xff,0xf1,0x50]

private def prior : List EVM.Storage.Log := [⟨10,[],[0x12]⟩]

private def initial (code child : Bytes) : State :=
  {ledger := {state := {logs := prior, refund := 55, transient := fun _ _ => 99},
              balance := fun x => if x.val == 20 then 100 else 0,
              code := fun x => if x.val == 20 then code else child}}

-- Each pair samples both the caller (20) and the child (21).
private structure Receipt where
  exit : Exit
  gasLeft : Nat
  balances : Nat × Nat := (100,0)
  logs : List EVM.Storage.Log := prior
  refund : Int := 55
  transient : Nat × Nat := (99,99)
  stored : Nat × Nat := (0,0)
  warm : Bool := false
  children : List Exit := []
  deriving BEq, Repr

private def trial (code : Bytes) (child : Bytes := []) (gas := 60000) : Option Receipt :=
  (run (initial code child) ⟨20,20,12,0,[],gas,false⟩).map fun o =>
    let j := o.pending
    let s := j.ledger.state
    {exit := o.exit, gasLeft := o.gasLeft, balances := (j.ledger.balance 20,j.ledger.balance 21),
     logs := s.logs, refund := s.refund, transient := (s.transient 20 0,s.transient 21 0),
     stored := (s.current 20 0,s.current 21 0), warm := j.warm 21, children := o.observed.map (·.exit)}

-- Confirm the same writes really commit on success in each frame.
#guard trial (writes ++ [0]) ==
  some {exit := .returned [], gasLeft := 37411, logs := prior ++ [⟨20,[],[]⟩],
        transient := (49,99), stored := (50,0)}
#guard trial (pay 9 ++ [0]) (writes ++ [0]) ==
  some {exit := .returned [], gasLeft := 28088, balances := (91,9), logs := prior ++ [⟨21,[],[]⟩],
        transient := (99,49), stored := (0,50), warm := true, children := [.returned []]}

-- Insufficient funds prevent child entry altogether.
#guard trial (pay 101 ++ [0]) (writes ++ [0]) ==
  some {exit := .returned [], gasLeft := 50677, warm := true}

-- REVERT retains remaining gas and data. Running out of gas retains neither.
#guard trial (writes ++ reject) == some {exit := .reverted [42], gasLeft := 37394}
#guard trial (writes ++ reject) [] 500 == some {exit := .exception, gasLeft := 0}

-- A handled child failure keeps the target warm and reports its revert data.
#guard trial (pay 9 ++ [0x60,1,0x5f,0xf3]) (writes ++ reject) ==
  some {exit := .returned [42], gasLeft := 28066, warm := true, children := [.reverted [42]]}
-- A failed parent undoes the child's successful payment, writes and log.
#guard trial (pay 9 ++ reject) (writes ++ [0]) ==
  some {exit := .reverted [42], gasLeft := 28074, children := [.returned []]}

-- An unsupported opcode produces no execution witness.
#guard trial [0xff] == none
