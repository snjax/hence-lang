import Hence.Core.Spec.Syntax

/-!
What the resolver guarantees about its result: every variable is bound, every
list of values has the length of its declaration, and a block that hands over
values does so on every path. `Spec.parse` tests it again, so theorems about
parsed sources do not depend on the resolver.
-/
namespace Hence.Core.Spec

mutual
/-- Only the first `n` variables occur. -/
def Expr.scoped (n : Nat) : Expr → Bool
  | .lit _ | .ctx _ => true
  | .var i => i < n
  | .read _ keys => scopedAll n keys
  | .op _ x y => x.scoped n && y.scoped n
  | .ite c x y => c.scoped n && x.scoped n && y.scoped n
def scopedAll (n : Nat) : List Expr → Bool
  | [] => true
  | e :: es => e.scoped n && scopedAll n es
end

/-- The end of the block can be reached without `return`. -/
def Body.falls : Body → Bool
  | .stop => true
  | .ret _ => false
  | .step _ _ _ rest | .inline _ _ _ _ _ rest => rest.falls
  | .branch _ _ yes no rest => (yes.falls || no.falls) && rest.falls

/-- `return` occurs, not counting transitions used inside. -/
def Body.returns : Body → Bool
  | .stop => false
  | .ret _ => true
  | .step _ _ _ rest | .inline _ _ _ _ _ rest => rest.returns
  | .branch _ _ yes no rest => yes.returns || no.returns || rest.returns

/-- The number of values handed over by `return`. -/
def Body.width : Body → Nat
  | .stop => 0
  | .ret es => es.length
  | .step _ _ _ rest | .inline _ _ _ _ _ rest => rest.width
  | .branch _ _ yes no rest => max yes.width (max no.width rest.width)

/-- The number of new variables. -/
def Step.width : Step → Nat
  | .bind _ | .choose .. | .create .. => 1
  | .call _ sig .. => (flat sig.outputs).length
  | .require .. | .write .. | .emit .. | .send .. => 0

def Change.scoped (n : Nat) : Change → Bool
  | .set e | .add e | .sub e => e.scoped n
  | .solve _ => true

def Step.formed (p : Spec) (n : Nat) : Step → Bool
  | .bind e => e.scoped n
  | .choose _ test => test.scoped (n+1)
  | .require test _ => test.scoped n
  | .write _ keys change => scopedAll n keys && change.scoped n
  | .emit event es => scopedAll n es && (p.events.find? (·.name == event)).any fun d =>
      (flat (d.inputs.map Prod.fst)).length == es.length
  | .call target sig es value _ _ => target.scoped n && scopedAll n es && value.scoped n &&
      (flat sig.inputs).length == es.length
  | .send target value => target.scoped n && value.scoped n
  | .create _ inputs es value => scopedAll n es && value.scoped n && (flat inputs).length == es.length

/-- `n` variables are bound before the block and `r` values are returned. -/
def Body.formed (p : Spec) (n r : Nat) : Body → Bool
  | .stop => true
  | .ret es => scopedAll n es && es.length == r
  | .step _ _ s rest => s.formed p n && rest.formed p (n + s.width) r
  | .branch _ test yes no rest => test.scoped n && yes.formed p n r && no.formed p n r && rest.formed p n r
  | .inline _ _ _ args body rest => scopedAll n args && body.formed p args.length body.width &&
      (body.width == 0 || !body.falls) && rest.formed p (n + body.width) r

def Method.formed (p : Spec) (m : Method) : Bool :=
  m.body.formed p (flat m.inputs).length (flat m.outputs).length &&
    ((flat m.outputs).length == 0 || !m.body.falls)

end Spec

/-- Zero is a value of every table, because every table starts with zeros. -/
def Spec.formed (p : Spec) : Bool :=
  p.tables.all (·.value.has 0) && p.creation.formed p && p.methods.all (·.formed p) &&
    p.receive.toList.all fun m => m.formed p && m.inputs.isEmpty

end Hence.Core
