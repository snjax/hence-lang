import FormalEVM.IR.Auto.ServiceEarlyBody

open FormalEVM.DSL Service Conjunction

#print axioms fails

private def guard0 : Service.Action := .rule ⟨[],.require (.lit 0) none⟩ none
private def guard1 : Service.Action := .rule ⟨[],.require (.lit 1) none⟩ none
private def check0 : Service.Action := .rule ⟨[],.check (.lit 0)⟩ none
private def pay : Service.Action := .send (.lit 3) (.lit 0) []
private def typed : Service.Action := .rule ⟨[],.require (.lit 0) (some ⟨"no",[],[]⟩)⟩ none
private def guarded : Service.Action := .rule ⟨[.lit 0],.require (.lit 0) none⟩ none

private def straight : Body := .finish [check0,guard1,guard0,pay] []
private def forked : Body := .branch [guard1,check0,guard0,pay] (.lit 1) (.finish [] []) straight

example (c : Context) (ts : List Ty) (rs : List Answer) :
    straight.run ts c {pending := rs} = reject rs :=
  fails (e := .lit 0) (by decide) (by simp [Expr.eval]) ts rs

example (c : Context) (ts : List Ty) (rs : List Answer) :
    forked.run ts c {pending := rs} = reject rs :=
  fails (e := .lit 0) (by decide) (by simp [Expr.eval]) ts rs

-- An early failure cannot consume even a matching answer to a later call.
#guard straight.run [] {} {} == some {result := .failure .empty}
#guard forked.run [] {} {pending := [.send true []]} == none

-- Preserve the first failure and all effects preceding it.
private def afterPay : Body := .branch [check0,pay,guard0] (.lit 1) straight straight
private def afterTyped : Body := .finish [guard1,typed,guard0] []
#guard initial afterPay == [check0]
#guard afterPay.run [] {} {pending := [.send true []]} ==
  some {result := .failure .empty, trace := [.call (.send 3 0) (.send true [])]}
#guard initial afterTyped == [guard1]
#guard afterTyped.run [] {} {} == some {result := .failure (.typed "no" [])}

-- Disabled guards cannot trigger the rule, nor can demands in an unselected branch.
#guard initial (.finish [guarded,guard0] []) == []
#guard Body.run [] {} {} (.branch [check0,guarded] (.lit 0) straight (.finish [] [])) ==
  some {result := .success []}
