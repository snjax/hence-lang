import FormalEVM.EVM.Storage

namespace FormalEVM.EVM.Storage.Tests

private def input : Input := ⟨[],0⟩
private def env : Env := { caller := 7, self := 9 }
private def empty : State := {}

/- SSTORE. Cold cost, warm cost, signed refund delta. -/
private def charges (original current value : Nat) : Nat × Nat × Int :=
  (sstoreCost false original current value,
   sstoreCost true original current value,
   refundDelta original current value)

example : charges 0 0 0 = (2200,100,0) := by decide +kernel
example : charges 0 0 1 = (22100,20000,0) := by decide +kernel
example : charges 0 1 0 = (2200,100,19900) := by decide +kernel
example : charges 0 1 1 = (2200,100,0) := by decide +kernel
example : charges 0 1 2 = (2200,100,0) := by decide +kernel
example : charges 1 1 0 = (5000,2900,4800) := by decide +kernel
example : charges 1 1 1 = (2200,100,0) := by decide +kernel
example : charges 1 1 2 = (5000,2900,0) := by decide +kernel
example : charges 1 0 0 = (2200,100,0) := by decide +kernel
example : charges 1 0 1 = (2200,100,-2000) := by decide +kernel
example : charges 1 0 2 = (2200,100,-4800) := by decide +kernel
example : charges 1 2 0 = (2200,100,4800) := by decide +kernel
example : charges 1 2 1 = (2200,100,2800) := by decide +kernel
example : charges 1 2 2 = (2200,100,0) := by decide +kernel
example : charges 1 2 3 = (2200,100,0) := by decide +kernel
example : cappedRefund 21004 19900 = 4200 := rfl
example : cappedRefund 25000 4800 = 4800 := rfl
example : cappedRefund 25000 (-4800) = 0 := rfl

/- Compose two PUSH0 instructions proven by EVM.Path with a cold SSTORE
   and a STOP. The sentry changes the threshold but not the debit. -/
private def noop : Bytes := [0x5f,0x5f,0x55,0]
private def atStore : Frame := ⟨2,[0,0],[]⟩
private def afterStore : Frame := ⟨3,[],[]⟩
private def stored := empty.store env 0 0

private theorem pushes : EVM.Path noop input {} 4 atStore := by
  refine EVM.Path.cons (g := 2) (paid := 2) (b := ⟨1,[0],[]⟩) rfl (by decide) ?_
  exact EVM.Path.cons (g := 2) (paid := 0) (b := atStore) rfl (by decide) (.refl _)

private theorem write : Path noop input env atStore empty 2200 2301 afterStore stored :=
  Path.cons (g := 2200) (guard := 2301) (paid := 0) (required := 0)
    (b := afterStore) (t := stored) rfl (by decide) (.refl _ _)

theorem sentry (gas : Nat) :
    run noop input env gas empty =
      if gas < 2305 then (.exception, empty) else (.done false [] (gas-2204), stored) := by
  have p := (Path.ofPure pushes).trans write
  exact p.terminal (g := 0) (r := false) (d := []) rfl (Nat.lt_succ_self gas)

example : run noop input env 2304 empty = (.exception, empty) := rfl
example : run noop input env 2305 empty = (.done false [] 101, stored) := rfl
example : run noop input { env with static := true } 50000 empty = (.exception, empty) := rfl

/- Two reads, first cold then warm. -/
private def twice : Bytes := [0x5f,0x54,0x50,0x5f,0x54,0]
example : run twice input { env with static := true } 2206 empty =
    (.done false [] 0, (empty.touch 0).touch 0) := rfl
example : run twice input env 2205 empty = (.exception, empty) := rfl
example : run twice input env 206 (empty.touch 0) =
    (.done false [] 0, ((empty.touch 0).touch 0).touch 0) := rfl
example : step [0x54] input env ⟨0,[2],[]⟩ { current := fun k => k+1 } =
    .next 2100 0 ⟨1,[3],[]⟩ (({ current := fun k => k+1 } : State).touch 2) := rfl

/- Roll back an actual clear and a LOG1 together. The snapshot already
   contains a log and a refund. A successful STOP commits all effects. -/
private def source : Env := { env with original := fun _ => 12 }
private def snapshot : State :=
  { current := source.original, logs := [⟨1,[2],[3]⟩], refund := 100 }
private def clearLog : Bytes := [0x5f,0x5f,0x55,0x60,0x12,0x5f,0x5f,0xa1,0x5f,0x5f]
private def applied : State :=
  { snapshot.store source 0 0 with logs := snapshot.logs ++ [⟨9,[0x12],[]⟩] }

set_option maxRecDepth 8192 in
example : run (clearLog ++ [0xfd]) input source 5775 snapshot =
    (.done true [] 10, snapshot) := rfl
set_option maxRecDepth 8192 in
example : run (clearLog ++ [0]) input source 5764 snapshot = (.exception, snapshot) := rfl
set_option maxRecDepth 8192 in
example : run (clearLog ++ [0]) input source 5765 snapshot = (.done false [] 0, applied) := rfl
example : applied.refund = 4900 ∧ applied.warm 0 ∧ applied.current 0 = 0 ∧
    applied.current 1 = 12 := by decide +kernel

/- LOG0 through LOG4 consume topics from the top of the stack in order.
   Offsets inside the current word may require a second word. -/
private def checkLog (k : Nat) : Bool :=
  let code := [UInt8.ofNat (0xa0+k)]
  let f : Frame := ⟨0,[31,2,11,12,13,14,15],[1]⟩
  let blocked := match step code input { env with static := true } f empty with
    | .exception => true
    | _ => false
  match step code input env f empty with
  | .next cost guard b t =>
    blocked && cost == 375 + 375*k + 8*2 + 3 && guard == 0 &&
    b.pc == 1 && b.stack == ([11,12,13,14,15].drop k) &&
    b.memory == 1 :: List.replicate 32 0 &&
    t.logs == [⟨9,[11,12,13,14].take k,[0,0]⟩]
  | _ => false

example : (List.range 5).all checkLog := by decide +kernel
example : step [0xa4] input env ⟨0,[0,0,1,2,3],[]⟩ empty = .exception := rfl
example : step [0x55] input env ⟨0,[0],[]⟩ empty = .exception := rfl
example : step [0x54] input env {} empty = .exception := rfl
example : step [0x20] input env ⟨0,[0],[]⟩ empty = .exception := rfl
example : step [0xa0] input env ⟨0,[modulus-1,0],[]⟩ empty =
    .next 375 0 ⟨1,[],[]⟩ { logs := [⟨9,[],[]⟩] } := rfl

/- CALLER, KECCAK256 and memory expansion. -/
example : run [0x33,0x5f,0x52,0x60,32,0x5f,0xf3] input env 15 empty =
    (.done false (EVM.write 32 7) 0, empty) := rfl
example : step [0x20] input env ⟨0,[modulus-1,0],[]⟩ empty =
    .next 30 0 ⟨1,[keccak []],[]⟩ empty := rfl
example : step [0x20] input env ⟨0,[0,33],[]⟩ empty =
    .next 48 0 ⟨1,[keccak (List.replicate 33 0)],List.replicate 33 0⟩ empty := rfl

private def abc :=
  match step [0x20] input env ⟨0,[0,3],[97,98,99]⟩ empty with
  | .next 36 0 b _ => b.stack
  | _ => []
example : abc = [0x4e03657aea45a94fc7d47ba826c8d667c0d1e6e33a64a036ec44f58fa12d6c45] := by
  decide +kernel

#print axioms rollback
#print axioms run_ofPure
#print axioms Path.terminal
#print axioms sentry

end FormalEVM.EVM.Storage.Tests
