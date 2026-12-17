import FormalEVM.Token.History

namespace FormalEVM.Token
open EVM
open DSL.Examples.Token (deployed)
attribute [local irreducible] arg Cell.slot Cell.key failed dirty sig

def footprint (i : Input) (e : Storage.Env) : Method → List Cell
  | .balanceOf => [.balance (arg i 4)]
  | .allowance => [.allowance (arg i 4) (arg i 36)]
  | .approve => [.allowance e.caller (arg i 4)]
  | .transfer => [.balance e.caller,.balance (arg i 4)]
  | .transferFrom => [.balance (arg i 4),.balance (arg i 36),.allowance (arg i 4) e.caller]
  | _ => []

def Message.keys (a : Message) (m : Method) : List Cell :=
  if failed m a.input = 0 ∧ dirty m a.input = 0 then footprint a.input a.env m else []

def Message.touched (a : Message) : List Cell :=
  ((bucket (slot (sig a.input))).map a.keys).getD []

theorem Message.touched_valid {a : Message} {m : Method} (ok : Decodes m a.input) :
    a.touched = footprint a.input a.env m :=
  Eq.trans (congrArg (fun o : Option Method => (o.map a.keys).getD [])
    (@selected a.input m ok.1))
    (show a.keys m = footprint a.input a.env m from
      ite_eq_left (show failed m a.input = 0 ∧ dirty m a.input = 0 from
        ⟨(checked m a.input).mpr ok.1,(clean m a.input).mpr ok.2⟩))

/-- A caller can also track cells which are never accessed in this history. -/
def cells (sender : Nat) (calls : List Boundary) (extra : List Cell := []) : List Cell :=
  (.balance sender :: extra) ++ calls.flatMap (fun b => b.message.touched)

def tracked (ks : List Cell) : Scope := fun k => k ∈ ks

def separated (ks : List Cell) : Bool :=
  ks.all fun a => ks.all fun b => decide (a.key = b.key ∨ a.slot ≠ b.slot)

theorem separated_sound {ks : List Cell} (h : separated ks = true) {k : Cell}
    (mem : k ∈ ks) : Apart (tracked ks) k := by
  intro j hj ne
  have p := List.all_eq_true.mp (List.all_eq_true.mp h k mem) j hj
  exact (of_decide_eq_true p |>.resolve_left ne).symm

/-- Any checked domain containing this message's keys suffices. The
    calldata, sender and value need not occur in the sample used to infer it. -/
theorem supportedBy {ks : List Cell} (h : separated ks = true) {a : Message}
    (hb : ∀ k ∈ a.touched, k ∈ ks) (caller : a.env.caller < 2^160) :
    a.Supported (tracked ks) := by
  refine ⟨caller,?_⟩
  intro m ok
  have inc : ∀ k ∈ footprint a.input a.env m,
      tracked ks k := by
    intro k hk
    rw [← Message.touched_valid ok] at hk
    exact hb k hk
  have sep := @separated_sound _ h
  cases m <;> simp only [footprint,Covers] at inc ⊢
  all_goals first | trivial | exact inc _ (.head _) | exact sep (inc _ (.head _)) | skip
  · exact ⟨inc _ (.head _),inc _ (.tail _ (.head _)),
      sep (inc _ (.head _)),sep (inc _ (.tail _ (.head _)))⟩
  · exact ⟨⟨inc _ (.head _),inc _ (.tail _ (.head _)),
      sep (inc _ (.head _)),sep (inc _ (.tail _ (.head _)))⟩,
      inc _ (.tail _ (.tail _ (.head _))),sep (inc _ (.tail _ (.tail _ (.head _))))⟩

theorem supported {sender : Nat} {calls : List Boundary} {extra : List Cell}
    (h : separated (cells sender calls extra) = true)
    {b : Boundary} (hb : b ∈ calls) (caller : b.message.env.caller < 2^160) :
    b.message.Supported (tracked (cells sender calls extra)) := by
  exact supportedBy h (fun _ hk =>
    List.mem_append_right _ (List.mem_flatMap.mpr ⟨b,hb,hk⟩)) caller

def CorrectHistory (sender addr gas : Nat) (access : Deployment.AccessList)
    (calls : List Boundary) (extra : List Cell := []) : Prop :=
  ∃ post, Deployment.run init sender addr 0 gas access =
      .created code post (Creation.deployGas sender addr access) ∧
      History code (tracked (cells sender calls extra)) calls post (deployed sender)
        (runHistory code calls post)

theorem checkedHistory (sender addr gas : Nat) (access : Deployment.AccessList)
    (good : sender ≠ 0) (caller : sender < 2^160)
    (funded : Creation.deployGas sender addr access ≤ gas)
    (calls : List Boundary) (extra : List Cell)
    (senders : ∀ b ∈ calls, b.message.env.caller < 2^160)
    (check : separated (cells sender calls extra) = true) :
    CorrectHistory sender addr gas access calls extra :=
  lifetime sender addr gas access _ good caller funded
    (separated_sound check (List.mem_append_left _ (.head _))) calls
    (fun b hb => supported check hb (senders b hb))

/-- A mismatch during a funded lifetime entails a concrete pair of distinct
    logical cells at one physical slot. No global cryptographic axiom. -/
theorem mismatch_collision (sender addr gas : Nat) (access : Deployment.AccessList)
    (good : sender ≠ 0) (caller : sender < 2^160)
    (funded : Creation.deployGas sender addr access ≤ gas)
    (calls : List Boundary) (extra : List Cell)
    (senders : ∀ b ∈ calls, b.message.env.caller < 2^160)
    (bad : ¬ CorrectHistory sender addr gas access calls extra) :
    ∃ a ∈ cells sender calls extra, ∃ b ∈ cells sender calls extra,
      a.key ≠ b.key ∧ a.slot = b.slot := by
  apply Classical.byContradiction
  intro no
  apply bad
  apply checkedHistory sender addr gas access good caller funded calls extra senders
  refine List.all_eq_true.mpr (fun a ha => List.all_eq_true.mpr (fun b hb => ?_))
  apply decide_eq_true
  by_cases eq : a.key = b.key
  · exact .inl eq
  · exact .inr (fun same => no ⟨a,ha,b,hb,eq,same⟩)

end FormalEVM.Token
