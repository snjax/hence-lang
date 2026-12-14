import FormalEVM.DSL.Pure
import FormalEVM.DSL.Registry
import FormalEVM.Exchange.Factory

namespace FormalEVM.Registry
open DSL DSL.Service
open World (Address Exit)
set_option maxRecDepth 15000
set_option maxHeartbeats 1000000

@[simp] private theorem fits (a : Address) : Ty.address.fits a.val = true :=
  decide_eq_true a.isLt

private def registry : Contract := {name:="Registry",methods:=[]}
private def scope : Scope := {contract:=registry,inputs:=[.address]}

private theorem argument (token : Address) :
    (Expr.eq (.arg 0) (.addr token.val)).typeOf scope = some .bool := by
  simp only [Expr.typeOf,fits];rfl

private theorem interaction (pool : Address) :
    (Service.Action.rule {clause:=.call ⟨.addr pool.val,setupABI,[.arg 0],.abi,.closed⟩}).scope scope =
      some {scope with responses:=[.unit]} := by
  change (if (Expr.addr pool.val).typeOf scope == some .address && true && true && true &&
    true && true && true then some {scope with responses:=[.unit]} else none) = _
  simp only [Expr.typeOf,fits];rfl

private theorem routeValid (c : Config) (values : List Ty) (found : Nat → Body) (absent : Body)
    (left : (found c.poolA.val).valid values scope = true)
    (right : (found c.poolB.val).valid values scope = true)
    (missing : absent.valid values scope = true) :
    (route c found absent).valid values scope = true := by
  simp [route,Body.valid,argument,left,right,missing]

theorem Config.valid (c : Config) : c.program.valid = true := by
  have read (pool : Address) : (Body.finish [] [.addr pool.val]).valid [.address] scope = true := by
    simp [Body.valid,Expr.typeOf]
  have set (pool : Address) :
      (Body.finish [.rule {clause:=.call ⟨.addr pool.val,setupABI,[.arg 0],.abi,.closed⟩}] []).valid [] scope = true := by
    simp [Body.valid,interaction]
  have h₁ : c.get.valid registry = true :=
    routeValid c [.address] (fun pool => .finish [] [.addr pool]) (.finish [] [.addr 0])
      (read _) (read _) rfl
  have h₂ : c.setup.valid registry = true :=
    routeValid c [] (fun pool => .finish [
      .rule {clause:=.call ⟨.addr pool,setupABI,[.arg 0],.abi,.closed⟩}] [])
      (.finish [.rule {clause:=.require (.boolean false) none}] []) (set _) (set _) rfl
  change (true && (c.get.valid registry && (c.setup.valid registry && true)) && true) = true
  rw [h₁,h₂];rfl

def request (pool : Address) (token : Nat) : Invocation :=
  .abi pool.val 0 setupABI [token] .abi .closed

def answer (ex : Exit) : Answer := .abi (World.Wire.decode .unit ex).reply

def plan (pool : Address) (token : Nat) (ex : Exit) : Service.Plan :=
  {result := if ex.success then .success [] else .failure .empty
   trace := [.call (request pool token) (answer ex)]}

def ctx (token : Nat) (sender : Address) (s : DSL.State) (ro : Bool) : Context :=
  {args:=[token],sender:=sender.val,read:=s,static:=ro}

variable {c : Config} {token : Nat} (clean : token < 2^160)
  (sender : Address) (s : DSL.State) (ro : Bool)
include clean

private theorem readPlan :
    c.get.execute 0 (ctx token sender s ro) [] =
      some {result := .success [(c.lookup token).val]} := by
  simp [Config.get,Entry.execute,route,ctx,Body.run,Expr.eval,Ty.fits,clean,
    Config.lookup,Service.Execution.close,wireArgs,Expr.output,c.poolA.isLt,c.poolB.isLt]
  by_cases x : token = c.tokenA.val
  · rw [ite_eq_left x,ite_eq_left x];rfl
  rw [ite_eq_right x,ite_eq_right x]
  by_cases y : token = c.tokenB.val <;> simp only [y,↓reduceIte] <;> rfl

private theorem setupPlan (pool : Address) (ex : Exit) :
    let action : Service.Action :=
      .rule {clause := .call ⟨.addr pool.val,setupABI,[.arg 0],.abi,.closed⟩}
    (Body.finish [action] []).run [] (ctx token sender s ro) {pending:=[answer ex]} =
      some (plan pool token ex) := by
  have hit : (Expr.addr pool.val).output .address (ctx token sender s ro) = some pool.val := by
    simp [Expr.output,Expr.eval]
  have wire : wireArgs (ctx token sender s ro) [.address] [.arg 0] = some [token] := by
    simp [wireArgs,Expr.output,Expr.eval,ctx,Ty.fits,clean]
  let f : Service.Execution := {pending:=[answer ex]}
  have step : Service.Execution.step (ctx token sender s ro) f
      (.rule {clause := .call ⟨.addr pool.val,setupABI,[.arg 0],.abi,.closed⟩}) =
        f.invoke ro (request pool token) := by
    change (do
      let some dst := (Expr.addr pool.val).output .address (ctx token sender s ro) | return f.fail
      let some vs := wireArgs (ctx token sender s ro) [.address] [.arg 0] | return f.fail
      let some n := (Expr.lit 0).output .uint (ctx token sender s ro) | return f.fail
      f.invoke ro (.abi dst n setupABI vs .abi .closed)) = _
    rw [hit,wire];rfl
  simp only [Body.run,List.foldlM,Option.pure_def,Option.bind_eq_bind]
  rw [step]
  cases ex <;> cases ro <;> rfl

private theorem setupResult (rs : List Answer) :
    c.setup.execute 0 (ctx token sender s ro) rs =
      if token = c.tokenA.val then
        (Body.finish [.rule {clause := .call ⟨.addr c.poolA.val,setupABI,[.arg 0],.abi,.closed⟩}] []).run
          [] (ctx token sender s ro) {pending:=rs}
      else if token = c.tokenB.val then
        (Body.finish [.rule {clause := .call ⟨.addr c.poolB.val,setupABI,[.arg 0],.abi,.closed⟩}] []).run
          [] (ctx token sender s ro) {pending:=rs}
      else reject rs := by
  simp [Entry.execute,Config.setup,route,Body.run,ctx,Expr.eval,Ty.fits,clean]
  by_cases left : token = c.tokenA.val
  · rw [ite_eq_left left,ite_eq_left left];rfl
  rw [ite_eq_right left,ite_eq_right left]
  by_cases right : token = c.tokenB.val
  · rw [ite_eq_left right,ite_eq_left right];rfl
  rw [ite_eq_right right,ite_eq_right right]
  cases rs <;> rfl

private theorem registered (known : (c.lookup token).val ≠ 0) (ex : Exit) :
    c.setup.execute 0 (ctx token sender s ro) [answer ex] = some (plan (c.lookup token) token ex) := by
  rw [setupResult clean]
  unfold Config.lookup at *
  split
  · exact setupPlan clean sender s ro c.poolA ex
  split
  · exact setupPlan clean sender s ro c.poolB ex
  next hb =>
    rw [ite_eq_right (by assumption),ite_eq_right hb] at known
    exact False.elim (known rfl)

private theorem unregistered (valid : c.Valid) (unknown : (c.lookup token).val = 0) :
    c.setup.execute 0 (ctx token sender s ro) [] = some {result := .failure .empty} := by
  rw [setupResult clean]
  unfold Config.lookup at unknown
  have ha := valid.2.2.2.1
  have hb := valid.2.2.2.2
  split
  · rw [ite_eq_left (by assumption)] at unknown;omega
  next left =>
    rw [ite_eq_right left] at unknown
    split
    · rw [ite_eq_left (by assumption)] at unknown;omega
    · rfl

variable {a : Ambient} (well : a.Valid) (free : a.value = 0)
include well

omit clean in
private theorem admits {target : Target} {rs : List Answer} {p : Service.Plan}
    (run : c.program.execute target a (ctx token sender DSL.empty ro) rs = some p)
    (pure : p.updates = []) :
    c.program.admits target a (ctx token sender DSL.empty ro) rs p.toOutcome DSL.empty := by
  have inv := Contract.stateless_invariant (contract:=c.program.base.contract) rfl rfl (a.inject DSL.empty)
  refine ⟨c.valid,well,Ambient.clean_empty,Ambient.clean_empty,fits sender,inv,p,run,rfl,?_⟩
  unfold Service.Plan.realizes
  split
  · rfl
  · exact ⟨pure ▸ Equations.nil_iff.mpr rfl, inv⟩

include free

theorem readSpec :
    c.program.admits (.named "getExchange") a (ctx token sender DSL.empty ro) []
      ⟨.success [(c.lookup token).val],[]⟩ DSL.empty := by
  refine admits sender ro well (p:={result:=.success [(c.lookup token).val]}) ?_ rfl
  change c.get.execute a.value (ctx token sender (a.inject DSL.empty) ro) [] = _
  rw [free,readPlan clean]

theorem setupSpec (known : (c.lookup token).val ≠ 0) (ex : Exit) :
    c.program.admits (.named "setup") a (ctx token sender DSL.empty ro) [answer ex]
      (plan (c.lookup token) token ex).toOutcome DSL.empty := by
  refine admits sender ro well ?_ rfl
  change c.setup.execute a.value (ctx token sender (a.inject DSL.empty) ro) [answer ex] = _
  rw [free,registered clean _ _ _ known]

theorem deniedSpec (valid : c.Valid) (unknown : (c.lookup token).val = 0) :
    c.program.admits (.named "setup") a (ctx token sender DSL.empty ro) []
      ⟨.failure .empty,[]⟩ DSL.empty := by
  refine admits sender ro well (p:={result:=.failure .empty}) ?_ rfl
  change c.setup.execute a.value (ctx token sender (a.inject DSL.empty) ro) [] = _
  rw [free,unregistered clean _ _ _ valid unknown]

end FormalEVM.Registry
