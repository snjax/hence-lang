import FormalEVM.IR.Auto.ServicePrefixEquiv

open FormalEVM.DSL Service PrefixEquiv

#print axioms PrefixEquiv.execute

private def checkX : Service.Action := .rule ⟨[],.check (.arg 0)⟩
private def demandX : Service.Action := .rule ⟨[],.require (.arg 0) none⟩
private def fail : Service.Action := .rule ⟨[],.require (.lit 0) none⟩
private def pay : Service.Action := .send (.lit 3) (.lit 0)
private def typed : Service.Action := .rule ⟨[],.require (.lit 0) (some ⟨"no",[],[]⟩)⟩

private def left : Body := .finish [demandX,checkX,demandX,pay] [.lit 2]
private def right : Body := .finish [checkX,demandX,checkX,pay] [.lit 2]
private def blocked : Body := .finish [fail,checkX] [.lit 1]
private def actual : Entry := ⟨"f",[.uint],[.uint],true,
  .branch [checkX,demandX,checkX] (.arg 0) left blocked⟩
private def model : Entry := {actual with
  body :=
    .branch [demandX,demandX,checkX] (.arg 0) right (.finish [checkX,fail,fail] [.lit 1])}

example (v : Nat) (c : Context) (rs : List Service.Answer) :
    actual.execute v c rs = model.execute v c rs :=
  PrefixEquiv.execute (by native_decide) v c rs

-- Each child has its own prefix, even after a shared effect.
#guard agrees (.branch [pay] (.lit 1) actual.body right)
  (.branch [pay] (.lit 1) model.body left)
#guard agrees (.finish [] []) (.finish [] [])
#guard !matchesEntry actual {model with name := "g"}
#guard !matchesEntry actual {model with inputs := []}
#guard !matchesEntry actual {model with outputs := []}
#guard !matchesEntry actual {model with payable := false}
#guard !agrees actual.body (.branch [checkX,demandX] (.lit 0) right blocked)
#guard !agrees actual.body (.branch [checkX,demandX] (.arg 0) right right)
#guard !agrees left (.finish [checkX,demandX,pay] [.lit 3])
#guard !agrees left (.finish [demandX,pay] [.lit 2])
#guard !agrees left (.finish [demandX,checkX,pay,checkX] [.lit 2])
#guard !agrees (.finish [typed,fail] []) (.finish [fail,typed] [])
#guard !agrees (.finish [checkX,pay,fail] []) (.finish [fail,pay,checkX] [])
#guard !agrees (.branch [fail] (.lit 0) left left) (.branch [] (.lit 0) blocked blocked)

private def query : Service.Action := .rule ⟨[],.call {
    target := .addr 1, method := ⟨"ready",[],.uint,.view⟩, args := [], dependency := .abi }⟩
private def answer : Service.Action := .rule ⟨[],.require (.response 0) none⟩
private def writeX : Service.Action := .rule ⟨[],.write (.scalar "x") (.assign (.arg 0))⟩
private def record : Service.Action := .rule ⟨[],.emit ⟨"seen",[],[]⟩⟩
private def staged : Body :=
  .finish [query,answer,checkX,answer,writeX,demandX,checkX,record,fail,fail] []

-- Start each run with the actual frame and previously received answers.
example (ts : List Ty) (c : Context) (f : Execution) :
    staged.run ts c f =
    (Body.finish [query,checkX,answer,writeX,checkX,demandX,record,fail] []).run ts c f := by
  exact PrefixEquiv.finish (by native_decide) _ _ _ _

#guard !agrees staged (.finish [query,checkX,writeX,checkX,demandX,record,fail] [])
#guard !agrees staged (.finish [query,checkX,answer,writeX,demandX,record,checkX,fail] [])
#guard !agrees staged (.finish [query,checkX,answer,record,checkX,demandX,writeX,fail] [])
#guard !agrees (.finish [query,answer,typed] []) (.finish [query,typed,answer] [])
#guard !agrees (.finish [checkX,query,checkX] []) (.finish [checkX,query] [])
#guard !agrees (.finish [pay,pay] []) (.finish [pay] [])
