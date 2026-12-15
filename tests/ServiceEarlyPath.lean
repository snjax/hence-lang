import FormalEVM.IR.Auto.ServiceEarlyBody

open FormalEVM.DSL Service Conjunction

#print axioms Conjunction.failsOnPath

private def testA : Expr := .arg 0
private def testB : Expr := .lt (.lit 0) (.scalar "shares")
private def t : Expr := .le (.lit 16) (.scalar "$value")
private def demand : Service.Action := .rule ⟨[],.require t none⟩
private def check : Service.Action := .rule ⟨[],.check testA⟩
private def typed : Service.Action := .rule ⟨[],.require t (some ⟨"bad",[],[]⟩)⟩
private def effect : Service.Action := .send (.lit 3) (.lit 0)
private def skip : Body := .finish [] []
private def probe (before after : List Service.Action) : Body :=
  .branch [check] testA
    (.branch before testB skip (.finish (after ++ [demand]) [])) skip
private def path := [(testA,true),(testB,false)]

example (c : Context) (answers : List Service.Answer)
    (hits : follows c path) (bad : t.eval {c with responses := []} ≠ some 1) :
    (probe [check,check] [check]).run [] c {pending := answers} = Service.reject answers :=
  failsOnPath (by native_decide) hits bad _ _

#guard prefixAt [] (probe [] []) == [check]
#guard prefixAt path (probe [] [check]) == [check,demand]
#guard prefixAt [(testA,false),(testB,false)] (probe [] []) == []
#guard prefixAt [(testA,true),(testB,true)] (probe [] []) == []
#guard prefixAt [(testB,true),(testA,false)] (probe [] []) == []
#guard prefixAt path (probe [effect] []) == []
#guard prefixAt path (probe [] [effect]) == []
#guard prefixAt path (probe [typed] []) == []
#guard prefixAt path (probe [] [typed]) == []
