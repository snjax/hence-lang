import FormalEVM.Proof.OracleClient
import FormalEVM.Proof.LibraryRouter

namespace FormalEVM.Proof.ViewRouter
open World World.Execution IR.Region
open Steps (push1 conditional)
open LibraryClient (refuse)
open OracleClient (finish returned)
set_option maxRecDepth 9000
set_option maxHeartbeats 900000

variable {c : Bytes} {pc : Nat} {j : State}

/-- The check runs for every view, including methods with an explicit assumption. -/
def resume (c : Bytes) (pc : Nat) :=
  sees c pc [.op 0x3d,.lit 1 31,.op 0x10,.op 0x16,.lit 2 (pc+13),.op 0x57] &&
  reject c (pc+9) &&
  sees c (pc+13) [.op 0x5b,.lit 1 32,.op 0x5f,.op 0xf3] &&
  decide (pc+13 ∈ EVM.jumpdests c)

theorem tail {p : Process} {m data : Bytes} {ok : Bool}
    (h : resume c pc = true) (loaded : image p = c)
    (atPc : p.cpu = ⟨pc,[if ok then 1 else 0],EVM.put m 0 (data.take 32)⟩)
    (buffer : p.returnData = data) :
    eval j p = some (finish j p.journal p.env.gas ok data p.observations) := by
  simp only [resume,sees,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨sz,⟨l,d⟩,lt,mask,⟨dst,to⟩,jump,_⟩,bad⟩,enter,⟨n,r⟩,z,ret,_⟩,valid⟩ := h
  let mem := EVM.put m 0 (data.take 32)
  let q := next p 2 ⟨pc+1,[data.length,if ok then 1 else 0],mem⟩ p.journal
  have op : opcode p = 0x3d := by rw [opcode,loaded,atPc]; exact sz
  have size : Straight p 2 q := by
    have h := step_returndatasize op
    rw [buffer,atPc] at h
    exact Straight.single h (by decide) (by simp)
  have code : image q = c := loaded
  have test : EVM.Path c (Pure.input q.env) q.cpu 22
      ⟨if ok = true ∧ 32 ≤ data.length then pc+13 else pc+9,[],mem⟩ := by
    let test := EVM.flag (31 < data.length)
    let bit := if ok then 1 else 0
    have eq : (if test &&& bit = 0 then pc+9 else pc+13) =
        (if ok = true ∧ 32 ≤ data.length then pc+13 else pc+9) := by
      unfold test EVM.flag bit
      cases ok <;> split <;> simp <;> omega
    rw [←eq]
    refine EVM.Path.first (g := 3) (b := ⟨pc+3,[31,data.length,bit],mem⟩) (push1 l d) (by simp) ?_
    refine EVM.Path.first (g := 3) (b := ⟨pc+4,[test,bit],mem⟩) ?_ (by simp) ?_
    · simp only [EVM.step,lt]; rfl
    refine EVM.Path.first (g := 3) (b := ⟨pc+5,[test &&& bit],mem⟩) ?_ (by simp) ?_
    · simp only [EVM.step,mask]
    refine EVM.Path.first (g := 3) (push2 dst to) (by simp) ?_
    exact EVM.Path.first (g := 10) (conditional jump valid) (by simp) (.refl _)
  unfold finish
  split
  next good =>
    rw [ite_eq_left good] at test
    have path : EVM.Path c (Pure.input q.env) q.cpu 28 ⟨pc+17,[0,32],mem⟩ := by
      refine test.trans (extra := 6) ?_
      refine EVM.Path.first (g := 1) (b := ⟨pc+14,[],mem⟩) (by simp only [EVM.step,enter]) (by simp) ?_
      refine EVM.Path.first (g := 3) (push1 n r) (by simp) ?_
      exact EVM.Path.first (g := 2) (Gate.pushZero z) (by simp) (.refl _)
    rw [← code] at path
    have full := size.trans (Straight.plain (p := q) path)
    split
    next low => exact full.low low j
    next enough =>
      let r := next q 28 ⟨pc+17,[0,32],mem⟩ q.journal
      have stop : EVM.step (image r) (Pure.input r.env) r.cpu = .halt 0 false (data.take 32) := by
        rw [show image r = c from loaded]
        change EVM.step c _ ⟨pc+17,[0,32],mem⟩ = _
        simp only [EVM.step,ret]
        change EVM.Action.halt (EVM.expand mem 0 32) false (EVM.slice mem 0 32) = _
        rw [(returned m data good.2).1,(returned m data good.2).2]
      have h := Execution.halt (halt_pure stop (Nat.zero_le _)) j
      change eval j r = some ⟨p.journal,.returned (data.take 32),p.env.gas-2-28,p.observations⟩ at h
      rw [Nat.sub_sub] at h
      exact full.path (by omega) j _ h
  next fail =>
    rw [ite_eq_right fail] at test
    by_cases low : p.env.gas < 2
    · exact size.low low j |>.trans (by unfold refuse; rw [ite_eq_left (by omega)])
    rw [size.path (by omega) j _ (LibraryRouter.denied bad code test (by simp))]
    change some (refuse j (p.env.gas-2) (22+5) p.observations) = _
    unfold refuse
    split <;> split <;> first | rfl | omega | simp [Nat.sub_sub]

end FormalEVM.Proof.ViewRouter
