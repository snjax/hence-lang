import Hence.Core.Sound
import Hence.Core.Exec.Build

/-! The smallest package. It accepts nothing and stores nothing, and its whole
certificate is computed here. This shows that the premises of
`Package.Certificate.guarantee` can be met. -/
namespace Hence.Core.Sound.Closed
open Hence.Core Exec
open EVM (Hash)
open Hence.Core.Storage

def spec : Core.Spec := {name := "Closed", creation := {name := "constructor", payable := true, body := .stop}}

/-- PUSH0 PUSH0 REVERT -/
def runtime : EVM.Bytes := [0x5f,0x5f,0xfd]

/-- Copies the runtime from an immediate and returns it. -/
def init : EVM.Bytes := [0x62,0x5f,0x5f,0xfd,0x5f,0x52,0x60,3,0x60,29,0xf3]

def package : Package where
  spec := spec
  runtime := runtime
  layout := {entries := []}
  places := []
  gas := []
  idle := 4
  -- Nothing here creates anything. The entry only shows how `system` below
  -- covers contracts that others create.
  children := [("Closed",init)]

theorem closed (s : Spec.State) (c : Spec.Ctx) (data : EVM.Bytes) :
    spec.enter s c (Abi.input spec data) = .fail .empty := by
  have none_ : Abi.target spec data = none := by unfold Abi.target; split <;> rfl
  unfold Abi.input
  split
  · rfl
  · rw [none_]; rfl

/-- Nothing is stored, so the empty storage represents every state. -/
theorem stands [Hash] (asked : List EVM.Bytes) (s : Spec.State) :
    Storage.Represents package.layout asked (fun _ => 0) (package.cells s) :=
  ⟨fun v => absurd v (by simp [Storage.Layout.Valid,package]),fun v => absurd v (by simp [Storage.Layout.Valid,package]),
    fun _ _ => rfl⟩

theorem run : package.Runtime where
  size := by decide
  complete := by decide
  owes := rfl
  explored := by
    intro w m
    refine ⟨5,((exec (Code.ofBytes runtime) 5 (w.route spec).start).toOption.getD []),?_,?_⟩
    · rcases List.mem_cons.mp m with rfl | m
      · rfl
      rw [List.mem_singleton.mp m]; rfl
    have shape : ∀ l ∈ ((exec (Code.ofBytes runtime) 5 (w.route spec).start).toOption.getD []),
        l.kind = .reverted ∧ l.data = .parts [] ∧ l.plain = true ∧ l.state.need ≤ w.claim package := by
      rcases List.mem_cons.mp m with rfl | m
      · decide
      rw [List.mem_singleton.mp m]; decide
    refine ⟨fun l h => (shape l h).2.2.1,fun l h => .inr (shape l h).2.2.2,fun l h => ?_⟩
    obtain ⟨kind,data,_⟩ := shape l h
    intro _ σ s _
    unfold Leaf.Fulfills
    rw [kind,data]
    exact ⟨.empty,closed s _ _ ▸ .now,rfl⟩

theorem kept : Spec.commit spec true .empty [] = .ok .empty := by
  have typed : Spec.Typed spec.tables .empty := fun _ h => absurd h List.not_mem_nil
  unfold Spec.commit
  rw [ite_eq_right (fun h => absurd h.2 (by decide)),ite_eq_right (by decide),
    ite_eq_right (by decide),ite_eq_right (by decide)]
  dsimp only
  rw [show Spec.State.empty.update [] = .empty from rfl,ite_eq_right (not_not_intro typed)]
  exact ite_eq_left ⟨fun _ _ => rfl,⟨typed,fun _ h => absurd h List.not_mem_nil⟩,.inl rfl⟩

theorem creates (c : Spec.Ctx) : spec.create c [] = .done ⟨.empty,[],[]⟩ := by
  unfold Core.Spec.create Spec.Method.flow
  rw [ite_eq_right (by decide),ite_eq_right (fun h => absurd h.2 (by decide))]
  change Spec.finish spec true [] [] {state := .empty, env := []} = _
  unfold Spec.finish
  rw [ite_eq_right (by decide),kept]

/-- Any sender, any value and any world. -/
theorem build : package.Built init 617 where
  complete := by decide
  formed := by decide
  size := by decide
  deposit := by decide
  clear := by decide
  usual c args ok := Abi.create_encoded (by decide) (by decide) (by decide) ok c
  explored := by
    refine ⟨20,((exec (Code.ofBytes init) 20 (birthRoute init.length).start).toOption.getD []),rfl,?_⟩
    intro l m
    have shape : l.plain = true ∧ l.state.need ≤ 617 ∧
        l.state.cost + EVM.Deployment.deposit runtime ≤ 617 ∧ l.kind = .returned ∧
        l.state.logs = [] ∧ l.data = .parts [⟨.word (.lit 6250493),29,3⟩] ∧ l.state.writes = [] := by
      revert l; decide
    refine ⟨shape.1,shape.2.1,shape.2.2.1,?_⟩
    intro _ σ o pre
    unfold Leaf.Begins
    rw [shape.2.2.2.1,shape.2.2.2.2.1,shape.2.2.2.2.2.1,shape.2.2.2.2.2.2]
    have done : Abi.create package.spec (ctx σ.base σ.frame) o.data = .done ⟨.empty,[],[]⟩ := by
      rw [Abi.create_strict rfl]
      dsimp only
      rw [ite_eq_right (fun h => h.elim (Nat.not_lt_zero _) nofun)]
      exact creates _
    have none_ : package.holes = [] := rfl
    have valid : Spec.Valid spec .empty := ⟨fun _ h => absurd h List.not_mem_nil,fun _ h => absurd h List.not_mem_nil⟩
    refine ⟨(Package.image_iff none_).mpr ?_,⟨.empty,[],[]⟩,done,valid,Package.fixed_none none_ _ _,.free rfl _ _,rfl,stands _ _⟩
    · change EVM.slice (EVM.write 32 (6250493 % EVM.modulus)) 29 3 ++ [] = runtime
      decide

theorem certificate : package.Certificate init 617 := ⟨run.frames rfl,build.constructor,by decide,by decide,by decide⟩

theorem guarantee : package.Guarantee init 617 := certificate.guarantee

/-! ### Created by others -/

/-- CREATE can run this constructor. -/
example : Exec.isolated (Code.ofBytes init) 20 {} = true := by decide

/-- Reading the clock is not possible under the modelled CREATE, but in a transaction. -/
example : Exec.isolated (Code.ofBytes [0x42,0x5f,0x5f,0xf3]) 20 {} = false ∧
    Exec.alone (Code.ofBytes [0x42,0x5f,0x5f,0xf3]) 20 {} = true := by decide

/-- A constructor that calls is refused by both. -/
example : Exec.alone (Code.ofBytes [0x5f,0x5f,0x5f,0x5f,0x5f,0x5f,0x5a,0xf1,0x5f,0x5f,0xf3]) 20 {} = false := by decide

def child : Child := ⟨"Closed",package,init,617⟩

/-- The contract, and whatever is created from its initcode by any contract
    that a transaction is sent to. -/
theorem system : package.Assurance init 617 [child] :=
  Package.System.assurance
    { main := certificate
      names := rfl
      each := fun _ m => by rw [List.mem_singleton.mp m]; exact certificate
      endowed := by decide }

/-- One of two branches creates a contract, then both create another one. -/
def twice : Spec.Method where
  name := "twice"
  body := .branch 0 (.lit 1) (.step 0 [] (.create "Closed" [] [] (.lit 0) .empty) .stop) .stop
    (.step 0 [] (.create "Closed" [] [] (.lit 0) .empty) .stop)

/-- 21000 for the transaction, 64 for the selector, 5000 for its own code and
    two times 617 with the part that CREATE keeps back. -/
example : let P := {package with spec := {spec with methods := [twice]}, gas := [("twice()",5000)]}
    {P with block := 100000}.Endowed init 617 [child] ∧
    (∀ m ∈ P.spec.methods, Package.callPrice m + 5000 + Package.births [child] m.body = 27316) := by
  decide

/-- One unit less than the creation of this contract itself needs. -/
example : ¬ {package with block := 53794}.Endowed init 617 [child] ∧
    {package with block := 53795}.Endowed init 617 [child] := by decide

/-! ### What cannot be certified

The specification permits every creation, so an initcode that never succeeds
has no certificate, whatever gas bound it claims. -/

/-- A plain order with the gas of a block. -/
def order : Order where
  world := {ledger := {state := {}}}
  sender := 1
  me := 2^159
  gas := 16777216

theorem lawful : order.Lawful where
  code := rfl
  nonce := rfl
  storage := rfl
  transient := rfl
  native := by decide
  funds := Nat.zero_le _
  ether := by
    have none_ : ∀ n, total (held fun _ => 0) n = 0 := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih => rw [total,ih]; unfold held; split <;> rfl
    unfold supply
    change total (held fun _ => 0) _ < _
    rw [none_]; exact Nat.two_pow_pos 256
  gas := by decide

/-- A certified creation succeeds here. -/
theorem must {P : Package} {code : EVM.Bytes} {need : Nat} (cert : P.Certificate code need)
    (same : P.spec = spec) (block : P.block = 16777216) (any : P.clock = none)
    (quiet : (birthGame order code).asked Hash.keccak = []) (small : code.length ≤ 49152) (plain : P.layout.named = []) :
    ∃ j, birth order code = some (.created j) := by
  have args : Spec.accepts P.spec.creation.inputs [] = true := by rw [same]; decide
  have usual : order.data = Abi.encode P.spec.creation.inputs [] := by rw [same]; rfl
  have whole : P.initcode code order = code := List.append_nil _
  obtain ⟨b,done,begins⟩ := cert.creation.creates (asked := []) lawful
    (fun _ e => nomatch any.symm.trans e)
    (by rw [whole,quiet]; exact fun _ m => m) (Storage.Collides.none_plain plain)
  have ends := begins.decided (by rw [whole]; exact small) (cert.affordable.enough (by rw [same]; decide) args usual rfl (by rw [block]; decide))
  unfold Package.Settles at ends
  dsimp only at ends
  rw [usual,cert.creation.usual _ args,same,creates] at ends
  obtain ⟨j,rfl,_⟩ := ends
  exact ⟨j,by rw [←whole]; exact done⟩

/-- PUSH0 PUSH0 REVERT as initcode. -/
theorem no_revert (need : Nat) : ¬ package.Certificate [0x5f,0x5f,0xfd] need := fun cert => by
  obtain ⟨j,h⟩ := must cert rfl rfl rfl rfl (by decide) rfl
  have : birth order [0x5f,0x5f,0xfd] = some (.failed []) := rfl
  rw [this] at h
  cases h

/-- INVALID as initcode. -/
theorem no_invalid (need : Nat) : ¬ package.Certificate [0xfe] need := fun cert => by
  obtain ⟨j,h⟩ := must cert rfl rfl rfl rfl (by decide) rfl
  have : birth order [0xfe] = some .exhausted := rfl
  rw [this] at h
  cases h

/-- A gas bound that no block can pay. -/
theorem no_claim (need block : Nat) :
    ¬ Package.Certificate {package with idle := 2^255, block} init need := fun cert => by
  have limit := cert.affordable.block
  have idle := cert.affordable.idle
  change block ≤ 2^32 at limit
  change 21000 + 2^255 ≤ block at idle
  omega

theorem no_creation_claim (block : Nat) :
    ¬ Package.Certificate {package with block} init (2^255) := fun cert => by
  have limit := cert.affordable.block
  have creation := cert.affordable.creation
  change block ≤ 2^32 at limit
  change _ + 2^255 ≤ block at creation
  omega

end Hence.Core.Sound.Closed
