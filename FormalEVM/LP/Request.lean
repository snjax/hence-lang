import FormalEVM.LP.Views
import FormalEVM.DSL.LP.Source

namespace FormalEVM.LP
open EVM
open Token (Method arg)
set_option maxRecDepth 12000
set_option maxHeartbeats 700000

def admits (s : DSL.State) (e : Storage.Env) (i : Input) (m : Method)
    (out : DSL.Outcome) (t : DSL.State) :=
  DSL.LP.program.contract.admits (method m).name
    {sender := e.caller, args := Token.arguments m i, read := s, static := e.static} [] out t

def result (s : DSL.State) (e : Storage.Env) (i : Input) : Method → DSL.Outcome × DSL.State
  | .name => readResult s .name
  | .symbol => readResult s .symbol
  | .decimals => readResult s .decimals
  | .totalSupply => readResult s .totalSupply
  | .balanceOf => readResult s (.balanceOf (arg i 4))
  | .allowance => readResult s (.allowance (arg i 4) (arg i 36))
  | .approve => DSL.LP.approveResult s e.caller (arg i 4) (arg i 36) e.static
  | .transfer => DSL.LP.sendResult s e.caller (arg i 4) (arg i 36) e.static
  | .transferFrom => DSL.LP.spendResult s (arg i 4) (arg i 36) e.caller (arg i 68) e.static

variable {m : Method} {s t : DSL.State} {e : Storage.Env} {i : Input} {out : DSL.Outcome}

private theorem read_iff (v : DSL.LP.View) (h : DSL.LP.Valid s)
    (who : e.caller < 2^160) (valid : v.Valid) :
    DSL.LP.contract.admits v.method
      {sender := e.caller, args := v.args, read := s, static := e.static} [] out t ↔
      (out,t) = readResult s v := by
  rw [DSL.LP.view_iff h who valid]
  exact Prod.mk.injEq .. |>.symm.to_iff

theorem admits_iff (ok : Decodes m i) (v : DSL.LP.Valid s) (who : e.caller < 2^160) :
    admits s e i m out t ↔ (out,t) = result s e i m := by
  cases m with
  | name => exact read_iff .name v who (by simp [DSL.LP.View.Valid,DSL.LP.View.args])
  | symbol => exact read_iff .symbol v who (by simp [DSL.LP.View.Valid,DSL.LP.View.args])
  | decimals => exact read_iff .decimals v who (by simp [DSL.LP.View.Valid,DSL.LP.View.args])
  | totalSupply => exact read_iff .totalSupply v who (by simp [DSL.LP.View.Valid,DSL.LP.View.args])
  | balanceOf =>
    have a := ok.first (by simp)
    exact read_iff (.balanceOf (arg i 4)) v who (by simp [DSL.LP.View.Valid,DSL.LP.View.args,a])
  | allowance =>
    have a := ok.first (by simp)
    have b := ok.second (by simp)
    exact read_iff (.allowance (arg i 4) (arg i 36)) v who
      (by simp [DSL.LP.View.Valid,DSL.LP.View.args,a,b])
  | approve =>
    exact DSL.LP.approve_iff v who (ok.first (by simp)) (show arg i 36 < 2^256 from read_lt 32 _)
  | transfer =>
    exact DSL.LP.transfer_iff v who (ok.first (by simp)) (show arg i 36 < 2^256 from read_lt 32 _)
  | transferFrom =>
    exact DSL.LP.transferFrom_iff v who (ok.first (by simp)) (ok.second (by simp))
      (show arg i 68 < 2^256 from read_lt 32 _)

end FormalEVM.LP
