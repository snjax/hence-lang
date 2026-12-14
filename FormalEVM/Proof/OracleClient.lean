import FormalEVM.Proof.LibraryClient
import FormalEVM.World.Metered

/-! Exact behavior of a STATICCALL client of a single ABI method
    (uint256,uint256) → uint256. No assumption about the returned word.
    The other dependency modes can further restrict the remote outcome. -/
namespace FormalEVM.Proof.OracleClient
open World World.Execution LibraryClient
open Steps (push1 conditional)
set_option maxRecDepth 9000
set_option maxHeartbeats 900000

variable {sig : Nat} {a : Address} {j : State} {f : Frame}

/-- Revert on failure or short return data. A longer successful return
    is decoded by the first word, irrespective of the trailing bytes. -/
def finish (entry post : State) (gas : Nat) (ok : Bool) (data : Bytes) (seen : List Observation) :
    Outcome :=
  if ok = true ∧ 32 ≤ data.length then
    if gas < 30 then ⟨entry,.exception,0,seen⟩
    else ⟨post,.returned (data.take 32),gas-30,seen⟩
  else refuse entry gas 29 seen

variable {w : Widths}

private theorem check (m : Bytes) (i : EVM.Input) (ok : Bool) (len : Nat) :
    EVM.Path (sized w true sig a) i ⟨56,[len,if ok then 1 else 0],m⟩ 22
      ⟨if ok = true ∧ 32 ≤ len then 67 else 63,[],m⟩ := by
  let test := EVM.flag (31 < len)
  let bit := if ok then 1 else 0
  have valid : (if test &&& bit = 0 then 63 else 67) =
      (if ok = true ∧ 32 ≤ len then 67 else 63) := by
    unfold test EVM.flag bit
    cases ok <;> split <;> simp <;> omega
  rw [← valid]
  refine EVM.Path.first (g := 3) (b := ⟨58,[31,len,bit],m⟩) (push1 rfl rfl) (by simp) ?_
  refine EVM.Path.first (g := 3) (b := ⟨59,[test,bit],m⟩) rfl (by simp) ?_
  refine EVM.Path.first (g := 3) (b := ⟨60,[test &&& bit],m⟩) rfl (by simp) ?_
  refine EVM.Path.first (g := 3) (b := ⟨62,[67,test &&& bit],m⟩) (push1 rfl rfl) (by simp) ?_
  exact EVM.Path.first (g := 10) (conditional rfl (by rw [sizedJumps]; decide)) (by simp) (.refl _)

private theorem reject (m : Bytes) (i : EVM.Input) :
    EVM.Path (sized w true sig a) i ⟨63,[],m⟩ 5 ⟨66,[0,0],m⟩ := by
  refine EVM.Path.first (g := 1) (b := ⟨64,[],m⟩) rfl (by simp) ?_
  refine EVM.Path.first (g := 2) (b := ⟨65,[0],m⟩) rfl (by simp) ?_
  exact EVM.Path.first (g := 2) rfl (by simp) (.refl _)

private theorem accept (m : Bytes) (i : EVM.Input) :
    EVM.Path (sized w true sig a) i ⟨67,[],m⟩ 6 ⟨71,[0,32],m⟩ := by
  refine EVM.Path.first (g := 1) (b := ⟨68,[],m⟩) rfl (by simp) ?_
  refine EVM.Path.first (g := 3) (b := ⟨70,[32],m⟩) (push1 rfl rfl) (by simp) ?_
  exact EVM.Path.first (g := 2) rfl (by simp) (.refl _)

private theorem returned (m data : Bytes) (size : 32 ≤ data.length) :
    EVM.expand (EVM.put m 0 (data.take 32)) 0 32 = 0 ∧
    EVM.slice (EVM.put m 0 (data.take 32)) 0 32 = data.take 32 := by
  have width : (data.take 32).length = 32 := by rw [List.length_take,Nat.min_eq_left size]
  have h := echo m _ width
  rw [List.take_of_length_le (Nat.le_of_eq width)] at h
  exact h


theorem resultSized {p : Process} {m data : Bytes} {ok : Bool}
    (loaded : image p = sized w true sig a)
    (atPc : p.cpu = ⟨55,[if ok then 1 else 0],EVM.put m 0 (data.take 32)⟩)
    (buffer : p.returnData = data) :
    eval j p = some (finish j p.journal p.env.gas ok data p.observations) := by
  let mem := EVM.put m 0 (data.take 32)
  let q := next p 2 ⟨56,[data.length,if ok then 1 else 0],mem⟩ p.journal
  have op : opcode p = 0x3d := by rw [opcode,loaded,atPc]; rfl
  have size : Straight p 2 q := by
    have h := step_returndatasize op
    rw [buffer,atPc] at h
    exact Straight.single h (by decide) (by simp)
  have code : image q = sized w true sig a := loaded
  have test := check (w := w) (sig := sig) (a := a) mem (Pure.input q.env) ok data.length
  unfold finish
  split
  next good =>
    rw [ite_eq_left good] at test
    have path := test.trans (accept _ _)
    rw [← code] at path
    have full := size.trans (Straight.plain (p := q) path)
    split
    next low => exact full.low low j
    next enough =>
      let r := next q 28 ⟨71,[0,32],mem⟩ q.journal
      have stop : EVM.step (image r) (Pure.input r.env) r.cpu = .halt 0 false (data.take 32) := by
        rw [show image r = sized w true sig a from loaded]
        change EVM.Action.halt (EVM.expand mem 0 32) false (EVM.slice mem 0 32) = _
        rw [(returned m data good.2).1,(returned m data good.2).2]
      have h := Execution.halt (halt_pure stop (Nat.zero_le _)) j
      change eval j r = some ⟨p.journal,.returned (data.take 32),p.env.gas-2-28,p.observations⟩ at h
      rw [Nat.sub_sub] at h
      exact full.path (by omega) j _ h
  next bad =>
    rw [ite_eq_right bad] at test
    have path := test.trans (reject _ _)
    rw [← code] at path
    have full := size.trans (Straight.plain (p := q) path)
    unfold refuse
    split
    next low => exact full.low low j
    next enough =>
      let r := next q 27 ⟨66,[0,0],mem⟩ q.journal
      have stop : EVM.step (image r) (Pure.input r.env) r.cpu = .halt 0 true [] := by
        rw [show image r = sized w true sig a from loaded]
        rfl
      have h := Execution.halt (halt_pure stop (Nat.zero_le _)) j
      change eval j r = some ⟨j,.reverted [],p.env.gas-2-27,p.observations⟩ at h
      rw [Nat.sub_sub] at h
      exact full.path (by omega) j _ h


theorem result {p : Process} {m data : Bytes} {ok : Bool}
    (loaded : image p = guardedRuntime sig a)
    (atPc : p.cpu = ⟨55,[if ok then 1 else 0],EVM.put m 0 (data.take 32)⟩)
    (buffer : p.returnData = data) :
    eval j p = some (finish j p.journal p.env.gas ok data p.observations) :=
  resultSized (w := pairWidths) (ok := ok) (m := m) loaded atPc buffer

end FormalEVM.Proof.OracleClient
