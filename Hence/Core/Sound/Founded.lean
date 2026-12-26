import Hence.Core.Sound.Open

/-! One creation that succeeds.

`Open.Guarantee` speaks about all histories. If no arguments let the constructor succeed, there is no
contract in any of them, and the guarantee holds for every bytecode. An example excludes this. It is
run on the machine of the certificate with the real Keccak function. -/
namespace Hence.Core
open EVM (Bytes Hash modulus)
open World hiding Bytes
open World.Execution Storage Sound

/-- What a deployer chooses. The default sender is some account that is not precompiled. -/
structure Sample where
  args : List Nat := []
  value : Nat := 0
  time : Nat := 0
  sender : Nat := 0xde9107e5
  deriving Repr, DecidableEq, Inhabited

namespace Sample
variable (x : Sample) (P : Package) (init : Bytes) (need : Nat)

def deployer : Address := Fin.ofNat _ x.sender
def place : Address := ⟨0xc0de00000000000000000001,by decide⟩

/-- The deployer owns what it sends, and nothing else exists. -/
def world : State :=
  {ledger := {state := {timestamp := Fin.ofNat _ x.time}, balance := fun a => if a = x.deployer then x.value else 0}}

def gas : Nat := EVM.Deployment.base (init ++ Abi.encode P.spec.creation.inputs x.args) + need

/-- A transaction with exactly the gas that the certificate asks for. -/
def order : Order := {
  world := x.world, sender := x.deployer, me := place, value := x.value, gas := x.gas P init need
  data := Abi.encode P.spec.creation.inputs x.args}

/-- Computed: the contract exists afterwards. -/
def founds : Bool :=
  Spec.accepts P.spec.creation.inputs x.args && decide (x.value < modulus) && decide (x.gas P init need < 2^64) &&
  -- nobody creates itself
  decide (x.deployer ≠ place) &&
  (match P.clock with | none => true | some n => decide (x.time % modulus < 2^n)) &&
  match birth (H := Hash.keccak) (x.order P init need) (P.initcode init (x.order P init need)) with
  | some (.created _) => true
  | _ => false

end Sample

/-- With these arguments the contract can be created. -/
structure Package.Founded (P : Package) (init : Bytes) (need : Nat) (x : Sample) : Prop where
  lawful : (x.order P init need).Lawful
  args : Spec.accepts P.spec.creation.inputs x.args = true
  ticks : P.Ticks (blockTime x.world)
  created : ∃ k, birth (H := Hash.keccak) (x.order P init need) (P.initcode init (x.order P init need)) = some (.created k)

theorem Package.Founded.of_check {P : Package} {init : Bytes} {need : Nat} {x : Sample}
    (ok : x.founds P init need = true) : P.Founded init need x := by
  simp only [Sample.founds,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨args,value⟩,gas⟩,_⟩,clock⟩,made⟩ := ok
  refine ⟨⟨rfl,rfl,rfl,rfl,show World.Calls.precompile Sample.place = false by decide,?_,?_,gas⟩,args,fun n e => ?_,?_⟩
  · change _ ≤ if x.deployer = x.deployer then x.value else 0
    rw [ite_eq_left rfl]; exact Nat.le_refl _
  · change supply (fun a => if a = x.deployer then x.value else 0) < _
    rw [supply_only]; exact value
  · rw [e] at clock
    exact of_decide_eq_true clock
  · split at made
    · exact ⟨_,‹_›⟩
    · cases made

/-- Nothing has to be shown for a world without a contract of ours. `nofun` proves the same, but it splits the types of all
arguments, and that takes a large part of the limit for a theorem. -/
theorem Open.unowned {p : World.Address → Child → Prop} (a : World.Address) (D : Child) (m : (a,D) ∈ ([] : Open.Ours)) : p a D :=
  absurd m List.not_mem_nil

/-- So some history contains the contract, and the guarantee says something about it. -/
theorem Package.Founded.history {C : Child} {cs : List Child} {x : Sample} (mem : C ∈ cs)
    (h : C.package.Founded C.init C.need x) (ticks : ∀ D ∈ cs, D.package.Ticks (blockTime x.world)) :
    letI := Hash.keccak
    ∃ asked l k, Open.History cs asked ⟨x.world,[]⟩ l ⟨k,[(Sample.place,C)]⟩ := by
  letI := Hash.keccak
  obtain ⟨k,made⟩ := h.created
  let o := x.order C.package C.init C.need
  have sized : Open.Sized x.world := fun _ => by change (0 : Nat) < _; decide
  have after : Open.founded o C [] (birth o (C.package.initcode C.init o)) = ⟨k,[(Sample.place,C)]⟩ := by rw [made]; rfl
  have made : Open.Steps cs ((birthGame o (C.package.initcode C.init o)).asked Hash.keccak) false ⟨x.world,[]⟩
      [.birth C o (birth o (C.package.initcode C.init o))]
      ⟨k,[(Sample.place,C)]⟩ :=
    .create ⟨mem,rfl,⟨Open.unowned,rfl,Nat.le_refl _,⟨fun _ h => h,fun _ _ h => h⟩,fun _ h => h,sized⟩,h.lawful,fun _ m => absurd m List.not_mem_nil⟩ (fun _ m => m)
      (by rw [after]; exact .done _)
  exact ⟨_,_,k,.next (.first h.lawful.ether sized ticks) made (.done _)⟩

end Hence.Core
