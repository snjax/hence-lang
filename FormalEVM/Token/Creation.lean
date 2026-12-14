import FormalEVM.Token.Cells
import FormalEVM.Proof.Segments
import FormalEVM.DSL.Examples.TokenComplete

/- Execution of the literal token initcode in a fresh account. The creator,
   attached value, gas, warm keys and outer frame log/refund accumulators
   are symbolic. Account creation and code-deposit charges are separate. -/
namespace FormalEVM.Token.Creation
open EVM DSL.Examples.Token

set_option maxRecDepth 12000
set_option maxHeartbeats 200000

def env (sender addr : Nat) : Storage.Env := {caller := sender, self := addr}

def transferID : Nat :=
  0xddf252ad1be2c89b69c2b068fc378daa952ba7f163c4a11628f55a4df523b3ef

def invalidReceiver : Bytes := write 4 0xec442f05 ++ write 32 0

def mint (sender addr : Nat) : Storage.Log :=
  ⟨addr,[transferID,0,sender],write 32 supply⟩

theorem signatures :
    transferID = keccak "Transfer(address,address,uint256)".toUTF8.toList ∧
    0xec442f05 = methodID "ERC20InvalidReceiver(address)" ∧
    ⟨"Transfer", [.address,.address,.uint], [true,true,false]⟩ ∈ DSL.Examples.Token.events ∧
    ⟨"ERC20InvalidReceiver",[.address]⟩ ∈ DSL.Examples.Token.errors := by decide +kernel

private theorem jumps : 80 ∈ jumpdests init ∧ 93 ∈ jumpdests init := by decide +kernel

variable (i : Input) (sender addr : Nat) (s : Storage.State)

private theorem valueGuard :
    Storage.Path init i (env sender addr) {} s 15 15
      ⟨if i.value = 0 then 4 else 93,[],[]⟩ s := by
  refine Storage.first (g := 2) (t := s) (b := ⟨1,[i.value],[]⟩) rfl (by simp) ?_
  refine Storage.first (g := 3) (t := s) (b := ⟨3,[93,i.value],[]⟩) rfl (by simp) ?_
  refine Storage.first (g := 10) (t := s) (b := ⟨if i.value = 0 then 4 else 93,[],[]⟩)
    (Storage.step_next ?_) (by simp) (.refl _ _)
  change (if i.value = 0 then Action.next 10 ⟨4,[],[]⟩ else
    if 93 ∈ jumpdests init then .next 10 ⟨93,[],[]⟩ else .exception) = _
  rw [ite_eq_left jumps.2]
  split <;> rfl

private theorem creatorGuard (nonpayable : i.value = 0) :
    Storage.Path init i (env sender addr) {} s 33 33
      ⟨if sender = 0 then 80 else 9,[],[]⟩ s := by
  have pre := valueGuard i sender addr s
  rw [ite_eq_left nonpayable] at pre
  refine Storage.join (k := 18) pre ?_
  refine Storage.first (g := 2) (t := s) (b := ⟨5,[sender],[]⟩) rfl (by simp) ?_
  refine Storage.first (g := 3) (t := s) (b := ⟨6,[flag (sender = 0)],[]⟩) rfl (by simp) ?_
  refine Storage.first (g := 3) (t := s) (b := ⟨8,[80,flag (sender = 0)],[]⟩) rfl (by simp) ?_
  refine Storage.first (g := 10) (t := s) (b := ⟨if sender = 0 then 80 else 9,[],[]⟩)
    (Storage.step_next ?_) (by simp) (.refl _ _)
  change (if flag (sender = 0) = 0 then Action.next 10 ⟨9,[],[]⟩ else
    if 80 ∈ jumpdests init then .next 10 ⟨80,[],[]⟩ else .exception) = _
  rw [ite_eq_left jumps.1]
  by_cases zero : sender = 0 <;> simp [flag,zero]

theorem attached (payment : i.value ≠ 0) (gas : Nat) :
    Storage.run init i (env sender addr) gas s =
    (if gas < 20 then (.exception,s) else (.done true [] (gas-20),s)) := by
  have pre := valueGuard i sender addr s
  rw [ite_eq_right payment] at pre
  have rest : Path init i ⟨93,[],[]⟩ 5 ⟨96,[0,0],[]⟩ := by
    refine Path.first (g := 1) (b := ⟨94,[],[]⟩) rfl (by simp) ?_
    refine Path.first (g := 2) (b := ⟨95,[0],[]⟩) rfl (by simp) ?_
    refine Path.first (g := 2) (b := ⟨96,[0,0],[]⟩) rfl (by simp) (.refl _)
  exact (Storage.join pre (.ofPure rest)).terminal (g := 0) (r := true) (d := []) rfl (Nat.lt_succ_self gas)

theorem zero (nonpayable : i.value = 0) (gas : Nat) :
    Storage.run init i (env 0 addr) gas s =
    (if gas < 54 then (.exception,s) else (.done true invalidReceiver (gas-54),s)) := by
  have pre := creatorGuard i 0 addr s nonpayable
  let m := put [] 0 (write 32 0xec442f05)
  have rest : Path init i ⟨80,[],[]⟩ 18 ⟨92,[28,36],m⟩ := by
    refine Path.first (g := 1) (b := ⟨81,[],[]⟩) rfl (by simp) ?_
    refine Path.first (g := 3) (b := ⟨86,[0xec442f05],[]⟩) rfl (by simp) ?_
    refine Path.first (g := 2) (b := ⟨87,[0,0xec442f05],[]⟩) rfl (by simp) ?_
    refine Path.first (g := 6) (b := ⟨88,[],m⟩) rfl (by simp) ?_
    refine Path.first (g := 3) (b := ⟨90,[36],m⟩) rfl (by simp) ?_
    refine Path.first (g := 3) (b := ⟨92,[28,36],m⟩) rfl (by simp) (.refl _)
  exact (Storage.join pre (.ofPure rest)).terminal (g := 3) (r := true) (d := invalidReceiver)
    (by apply Storage.step_halt
        change Action.halt (expand m 28 36) true (slice m 28 36) = _
        congr 1 <;> decide +kernel) (Nat.lt_succ_self gas)


private def atKey (creator : Nat) : Frame :=
  ⟨28,[balanceSlot creator,supply,supply],write 32 creator ++ write 32 0⟩

private theorem beforeStore (nonpayable : i.value = 0) (good : sender ≠ 0) :
    Storage.Path init i (env sender addr) {} s 99 99 (atKey sender) s := by
  have pre := creatorGuard i sender addr s nonpayable
  rw [ite_eq_right good] at pre
  let m := put [] 0 (write 32 sender)
  refine Storage.join (k := 66) pre ?_
  refine Storage.first (g := 3) (t := s) (b := ⟨20,[supply],[]⟩) rfl (by simp) ?_
  refine Storage.first (g := 3) (t := s) (b := ⟨21,[supply,supply],[]⟩) rfl (by simp) ?_
  refine Storage.first (g := 2) (t := s) (b := ⟨22,[sender,supply,supply],[]⟩) rfl (by simp) ?_
  refine Storage.first (g := 2) (t := s) (b := ⟨23,[0,sender,supply,supply],[]⟩) rfl (by simp) ?_
  refine Storage.first (g := 6) (t := s) (b := ⟨24,[supply,supply],m⟩) (Storage.step_next ?_) (by simp) ?_
  · change Action.next (3 + expand [] 0 32) ⟨24,[supply,supply],m⟩ = _
    rw [show 3 + expand [] 0 32 = 6 by decide +kernel]
  refine Storage.first (g := 3) (t := s) (b := ⟨26,[64,supply,supply],m⟩) rfl (by simp) ?_
  refine Storage.first (g := 2) (t := s) (b := ⟨27,[0,64,supply,supply],m⟩) rfl (by simp) ?_
  refine Storage.first (g := 45) (t := s) (b := atKey sender) ?_ (by simp [atKey]) (.refl _ _)
  change Storage.Action.next (42 + expand m 0 64) 0
    ⟨28, [keccak (slice m 0 64),supply,supply],Storage.extend m 0 64⟩ s = _
  rw [expand,show m.length = 32 by rfl]
  rfl

def writeCost (creator : Nat) (state : Storage.State) :=
  if state.warm (balanceSlot creator) then 20000 else 22100

def issued (creator address : Nat) (state : Storage.State) :=
  state.store (env creator address) (balanceSlot creator) supply

def installed (creator address : Nat) (state : Storage.State) : Storage.State :=
  {issued creator address state with logs := state.logs ++ [mint creator address]}

private theorem store (fresh : s.current (balanceSlot sender) = 0) :
    Storage.Path init i (env sender addr) (atKey sender) s (writeCost sender s) (writeCost sender s)
      ⟨29,[supply],write 32 sender ++ write 32 0⟩ (issued sender addr s) := by
  have bound : 2301 ≤ writeCost sender s := by unfold writeCost; split <;> decide
  have h : Storage.Path init i (env sender addr) (atKey sender) s (writeCost sender s)
      (max 2301 (writeCost sender s)) ⟨29,[supply],write 32 sender ++ write 32 0⟩
      (issued sender addr s) := by
    apply Storage.guarded
    · change Storage.Action.next
        (Storage.sstoreCost (s.warm (balanceSlot sender)) 0 (s.current (balanceSlot sender)) supply)
        2301 _ (issued sender addr s) = _
      rw [fresh]
      unfold writeCost
      cases s.warm (balanceSlot sender) <;> rfl
    · simp; omega
  rwa [Nat.max_eq_right bound] at h

private def eventMem := write 32 supply ++ write 32 0

private theorem event :
    Storage.Path init i (env sender addr)
      ⟨29,[supply],write 32 sender ++ write 32 0⟩ (issued sender addr s) 1773 1773
      ⟨70,[],eventMem⟩ (installed sender addr s) := by
  let m := write 32 sender ++ write 32 0
  let t := issued sender addr s
  refine Storage.first (g := 2) (t := t) (b := ⟨30,[0,supply],m⟩) rfl (by simp) ?_
  refine Storage.first (g := 3) (t := t) (b := ⟨31,[],eventMem⟩) (Storage.step_next ?_) (by simp) ?_
  · change Action.next (3+expand m 0 32) ⟨31,[],eventMem⟩ = _
    rw [expand,show m.length = 64 by rfl]
    rfl
  refine Storage.first (g := 2) (t := t) (b := ⟨32,[sender],eventMem⟩) rfl (by simp) ?_
  refine Storage.first (g := 2) (t := t) (b := ⟨33,[0,sender],eventMem⟩) rfl (by simp) ?_
  refine Storage.first (g := 3) (t := t) (b := ⟨66,[read 32 (init.drop 34),0,sender],eventMem⟩) rfl (by simp) ?_
  rw [show read 32 (init.drop 34) = transferID by decide +kernel]
  refine Storage.first (g := 3) (t := t) (b := ⟨68,[32,transferID,0,sender],eventMem⟩) rfl (by simp) ?_
  refine Storage.first (g := 2) (t := t) (b := ⟨69,[0,32,transferID,0,sender],eventMem⟩) rfl (by simp) ?_
  refine Storage.first (g := 1756) (t := installed sender addr s)
    (b := ⟨70,[],eventMem⟩) ?_ (by simp) (.refl _ _)
  change Storage.Action.next (375 + 375*3 + 8*32 + expand eventMem 0 32) 0
    ⟨70,[],Storage.extend eventMem 0 32⟩
    {t with logs := t.logs ++ [⟨addr,[transferID,0,sender],slice eventMem 0 32⟩]} = _
  rw [show 375 + 375*3 + 8*32 + expand eventMem 0 32 = 1756 by decide +kernel,
      show Storage.extend eventMem 0 32 = eventMem by decide +kernel,
      show slice eventMem 0 32 = write 32 supply by decide +kernel]
  rfl

private theorem codeLen : code.length = 725 := by decide +kernel

private theorem returnPath :
    Path init i ⟨70,[],eventMem⟩ 149 ⟨79,[0,725],code⟩ := by
  refine Path.first (g := 3) (b := ⟨73,[725],eventMem⟩) rfl (by simp) ?_
  refine Path.first (g := 3) (b := ⟨74,[725,725],eventMem⟩) rfl (by simp) ?_
  refine Path.first (g := 3) (b := ⟨76,[97,725,725],eventMem⟩) rfl (by simp) ?_
  refine Path.first (g := 2) (b := ⟨77,[0,97,725,725],eventMem⟩) rfl (by simp) ?_
  refine Path.first (g := 136) (b := ⟨78,[725],code⟩) ?_ (by simp) ?_
  · change Action.next (3+3*words 725+expand eventMem 0 725)
      ⟨78,[725],put eventMem 0 (slice init 97 725)⟩ = _
    have body : slice init 97 725 = code := by
      unfold slice
      rw [show init.drop 97 = code by rfl]
      simp [List.take_of_length_le (Nat.le_of_eq codeLen),codeLen]
    have cp : put eventMem 0 code = code := by
      have len : eventMem.length = 64 := by rfl
      have nonempty : code.isEmpty = false := by rfl
      simp [put,nonempty,slice,codeLen,List.drop_eq_nil_of_le (show eventMem.length ≤ 725 by omega)]
    rw [body,cp,show 3+3*words 725+expand eventMem 0 725 = 136 by decide +kernel]
  exact Path.first (g := 2) (b := ⟨79,[0,725],code⟩) rfl (by simp) (.refl _)

private theorem returned (e : Storage.Env) :
    Storage.step init i e ⟨79,[0,725],code⟩ s = .halt 0 false code := by
  apply Storage.step_halt
  change Action.halt (expand code 0 725) false (slice code 0 725) = _
  simp [slice,expand,List.take_of_length_le (Nat.le_of_eq codeLen),codeLen]

def cost (creator : Nat) (state : Storage.State) :=
  if state.warm (balanceSlot creator) then 22021 else 24121

theorem accepted (nonpayable : i.value = 0) (good : sender ≠ 0)
    (fresh : s.current (balanceSlot sender) = 0) (gas : Nat) :
    Storage.run init i (env sender addr) gas s =
      if gas < cost sender s then (.exception,s)
      else (.done false code (gas-cost sender s),installed sender addr s) := by
  have path := Storage.join (Storage.join (beforeStore i sender addr s nonpayable good)
    (store i sender addr s fresh)) (Storage.join (event i sender addr s) (.ofPure (returnPath i)))
  have total : 99 + writeCost sender s + (1773 + 149) = cost sender s := by
    unfold cost writeCost
    split <;> rfl
  rw [total] at path
  rw [Storage.stop path (returned i _ _)]
  rfl

/-- Every representable cell is initially zero. Access-list warmth and
    any earlier logs or refunds are independent parameters. -/
def Fresh (state : Storage.State) : Prop := ∀ k, k < modulus → state.current k = 0

/-- Per observed balance or allowance, this is the exact physical
    separation needed to represent the abstract initialized state.
    No global hash injectivity hypothesis is introduced. -/
theorem cell (good : sender ≠ 0) (fresh : Fresh s) (c : Cell) :
    c.Matches (installed sender addr s) (deployed sender) ↔ c.Separate (.balance sender) := by
  rw [deployed,ite_eq_right good]
  let issue := Cell.balance sender
  change c.Matches (s.store (env sender addr) issue.slot supply)
    (DSL.replace DSL.empty issue.key supply) ↔ c.Separate issue
  constructor
  · intro matched distinct collision
    unfold Cell.Matches at matched
    rw [collision, Storage.State.store_at, DSL.replace,ite_eq_right distinct] at matched
    exact (by decide : supply ≠ 0) matched
  · intro separate
    have empty : c.Matches s DSL.empty := fresh c.slot c.slot_lt
    exact empty.store _ _ separate

def charge (creator : Nat) (state : Storage.State) :=
  if creator = 0 then 54 else cost creator state

/-- This relation reads the actual bytes, log topics and written amount
    from the DSL outcome and post-state. Out-of-gas rolls back the whole
    operation. The separate nonpayable guard handles attached ETH. -/
def Realizes (creator address gas : Nat) (before : Storage.State)
    (out : DSL.Outcome) (next : DSL.State) (result : Storage.Outcome) : Prop :=
  let need := charge creator before
  if gas < need then result = (.exception,before) else
  (match out.result, out.trace with
   | .failure (.typed "ERC20InvalidReceiver" [a]), [] =>
     result = (.done true (write 4 (methodID "ERC20InvalidReceiver(address)") ++ write 32 a)
       (gas-need), before)
   | .success 0, [.log "Transfer" [src,dst,amount]] =>
     let log : Storage.Log :=
       ⟨address,[keccak "Transfer(address,address,uint256)".toUTF8.toList,src,dst],write 32 amount⟩
     let written := before.store (env creator address) (balanceSlot creator) (next (bal creator))
     result = (.done false code (gas-need),{written with logs := before.logs ++ [log]})
   | _, _ => False) ∧
  ∀ c : Cell, c.Matches result.2 next ↔ creator = 0 ∨ c.Separate (.balance creator)

/-- Every admitted DSL initialization determines the actual execution,
    including the precise minimum gas, log, return bytes and all storage
    observations. Coverage is supplied independently by deploy_iff. -/
theorem conforms (caller : sender < 2^160) (fresh : Fresh s) (nonpayable : i.value = 0)
    (gas : Nat) {out : DSL.Outcome} {next : DSL.State}
    (spec : DSL.Examples.Token.initializes sender [] out next) :
    Realizes sender addr gas s out next (Storage.run init i (env sender addr) gas s) := by
  obtain ⟨rfl,rfl⟩ := (deploy_iff caller).mp spec
  unfold Realizes charge
  dsimp only
  by_cases good : sender = 0
  · subst sender
    rw [zero i addr s nonpayable]
    simp only [deployPlan,deployed,ite_true,← signatures.2.1]
    split
    · rfl
    · refine ⟨rfl,?_⟩
      intro c
      exact iff_of_true (fresh c.slot c.slot_lt) (Or.inl trivial)
  · have unused : s.current (balanceSlot sender) = 0 :=
      fresh _ (Cell.slot_lt (.balance sender))
    rw [accepted i sender addr s nonpayable good unused]
    simp only [deployPlan,ite_eq_right good]
    split
    · rfl
    · refine ⟨?_,?_⟩
      · have val : deployed sender (bal sender) = supply := by
          simp [deployed,good,DSL.replace]
        simp only [val,← signatures.1]
        rfl
      · intro c
        exact (cell sender addr s good fresh c).trans
          ⟨Or.inr,fun h => h.resolve_left good⟩

theorem complete (caller : sender < 2^160) (fresh : Fresh s) (nonpayable : i.value = 0)
    (gas : Nat) :
    ∃ out next, DSL.Examples.Token.initializes sender [] out next ∧
      Realizes sender addr gas s out next (Storage.run init i (env sender addr) gas s) := by
  have spec := (deploy_iff caller).mpr ⟨rfl,rfl⟩
  exact ⟨_,_,spec,conforms i sender addr s caller fresh nonpayable gas spec⟩

end FormalEVM.Token.Creation
