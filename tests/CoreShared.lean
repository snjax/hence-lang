import Hence.Core.Exec.Verify

/-! Conditions of a function that several methods call. They are proved for any arguments, so nothing
names the tables behind the storage that the function reads. -/
open Lean Meta Elab Hence.Core Hence.Core.Exec

/-- The function has loaded two slots and has seen that the first value is smaller than the second. At
the place where its paths meet it owes that the words `a` and `b` are in this order. -/
def compared (a b : W) : Leaf :=
  ⟨{path := [.test (.bin .lt (.var 1) (.var 2)) true,.name 2 (.sel 0 (.lit 1)),.name 1 (.sel 0 (.lit 0))], vars := 3},.fault,.parts [],
    some (.start {pc := 0, vars := [], args := [], law := .rel .lt (.arg 0) (.arg 1), rank := .num (.lit 0), bound := 0, price := 0}
      [a,b])⟩

/-- `owes n : l` proves for any arguments what the path `l` owes, as a certificate does it. -/
elab "owes " name:ident " : " leaf:term : command => Command.liftTermElabM do
  let .ok spec := Spec.parse "contract Any {}" | throwError "no contract"
  let l ← Term.withSynthesize <| Term.elabTermEnsuringType leaf (some (.const ``Leaf []))
  let l ← Verify.define (name.getId ++ `leaf) (.const ``Leaf []) (toExpr (← Verify.evalAs Leaf (.const ``Leaf []) l))
  let type := Expr.app (.const ``Leaf.Always []) l
  let goal ← mkFreshExprSyntheticOpaqueMVar type
  let rest ← Tactic.run goal.mvarId! <| do
    try Verify.always {
      package := .const ``Bool.true [], spec, leaf := name.getId ++ `leaf, low := .anonymous, method := .anonymous
      flow := .anonymous, kind := .fault, inputs := []} (← Tactic.getMainGoal)
    catch _ => throwError "open"
    Tactic.setGoals []
  unless rest.isEmpty do throwError "open"
  Verify.theorem_ name.getId type goal

-- the tests and the statement speak about the same places of the storage
owes same : compared (.sel 0 (.lit 0)) (.sel 0 (.lit 1))
owes mixed : compared (.sel 0 (.lit 0)) (.var 2)

/-- error: open -/
#guard_msgs in owes swapped : compared (.sel 0 (.lit 1)) (.sel 0 (.lit 0))
-- another slot
/-- error: open -/
#guard_msgs in owes other : compared (.sel 0 (.lit 0)) (.sel 0 (.lit 2))
-- after a call the slot can hold anything
/-- error: open -/
#guard_msgs in owes after : compared (.sel 0 (.lit 0)) (.sel 5 (.lit 1))
-- transient storage has places of its own
/-- error: open -/
#guard_msgs in owes transient : compared (.sel 0 (.lit 0)) (.tsel 0 (.lit 1))

/-! A caller can know more than the function: which of three amounts it asks for, say. A term of the function is then
simpler in the caller, and it may have no name there. The condition is still the same one. -/

/-- A path that arrives at a loop with these words. -/
def arrival (path : List Fact) (vars : Nat) (now : List W) : Leaf :=
  ⟨{path, vars},.fault,[],
    some (.start {pc := 0, vars := [], args := [], law := .rel .lt (.arg 0) (.arg 1), rank := .num (.lit 0), bound := 0, price := 0} now)⟩

/-- The function takes `x` for the index 0 and `y` for the others, without a jump. -/
def chosen : Leaf := arrival [.name 4 (.bin .mul (.bin .xor (.var 1) (.var 2)) (.un .iszero (.var 3)))] 5
  [.var 1,.var 2,.var 3,.bin .xor (.var 2) (.var 4)]
/-- The caller has the words 7 and 8 and the index 9. -/
def caller (path : List Fact) (word : W) : Leaf := arrival path 11 [.var 7,.var 8,.var 9,.bin .xor (.var 8) word]

-- the index is not 0, so the product is 0 and has no name
example : ((caller [.test (.var 9) true] (.lit 0)).guess chosen).isSome := by native_decide
-- the index is 0, so the second factor is 1
example : ((caller [.name 10 (.bin .mul (.bin .xor (.var 7) (.var 8)) (.lit 1)),.test (.var 9) false] (.var 10)).guess chosen).isSome := by
  native_decide
-- the caller does not know the index
example : ((caller [] (.lit 0)).guess chosen).isNone := by native_decide
example : ((caller [.name 10 (.bin .mul (.bin .xor (.var 7) (.var 8)) (.lit 1))] (.var 10)).guess chosen).isNone := by native_decide
-- it knows the opposite
example : ((caller [.test (.var 9) false] (.lit 0)).guess chosen).isNone := by native_decide

-- Each word has the one before it twice. A caller that has none of them must not write them out, since the last has `2^100` parts.
example : ((arrival [] 3 [.var 1,.var 2]).guess
    (arrival ((List.range 100).map fun i => .name (102-i) (.bin .xor (.var (101-i)) (.var (101-i)))) 103 [.var 1,.var 2])).isNone := by
  native_decide

/-! A method can have thousands of paths, and the memory after a few calls shares almost all of its parts. -/

/-- The proofs about as many paths as the engine takes become one statement about their list, and the list can be computed.
In one definition they are too deep for the compiler, even as a tree. -/
elab "gather_many" : command => Command.liftTermElabM <| Verify.unhurried do
  let pair ← mkAppM ``Prod #[.const ``Nat [],.const ``Nat []]
  let less ← withLocalDeclD `x pair fun x => do
    mkLambdaFVars #[x] (← mkAppM ``LT.lt #[← mkAppM ``Prod.fst #[x],← mkAppM ``Prod.snd #[x]])
  let paths ← (Array.range Exec.crowd).mapM fun i => return (toExpr (i,i+1),← mkAppM ``Nat.lt_succ_self #[mkNatLit i])
  discard <| Verify.gather `many pair less paths

gather_many

example : ∀ x ∈ many, x.1 < x.2 := many.all
-- none is lost, and they keep their order
example : many = (List.range Exec.crowd).map fun i => (i,i+1) := by native_decide

-- Every sum has the one before it twice, so a walk that forgets what it has seen takes `2^60` steps.
run_meta withLocalDeclD `d (.const ``Hence.EVM.Bytes []) fun d => do
  let e ← mkAppM ``Hence.EVM.read #[mkNatLit 32,d]
  let mut sum := e
  for _ in [0:60] do sum ← mkAppM ``HAdd.hAdd #[sum,sum]
  withLocalDeclD `h (← mkEq sum (mkNatLit 0)) fun _ => do
    let goal ← mkFreshExprSyntheticOpaqueMVar (← mkEq (mkNatLit 0) e)
    let some g ← Tactic.nameAll goal.mvarId! #[(e,`word)] | throwError "no names"
    g.withContext do
      let some h := (← getLCtx).findFromUserName? `h | throwError "the fact is gone"
      let some x := (← getLCtx).findFromUserName? `word | throwError "no name"
      for t in [h.type,← g.getType] do
        if (t.find? (·.isAppOf ``Hence.EVM.read)).isSome || !t.containsFVar x.fvarId then
          throwError "the number kept its old form"

/-! Code with 2^60 paths that lead nowhere is refused as soon as one of them has been followed. -/

/-- `n` branches in a row, each on another bit of the ether paid, that go on at the same place. Then comes `after`. -/
def forks (n : Nat) (after : List UInt8) : Hence.EVM.Bytes :=
  (List.range n).flatMap (fun i => let d := 12*i+11
    [0x34,0x60,i.toUInt8,0x1c,0x60,1,0x16,0x61,(d/256).toUInt8,(d%256).toUInt8,0x57,0x5b]) ++ after

def answer (code : Hence.EVM.Bytes) : String ⊕ Nat :=
  match Exec.listed (.ofBytes code) 1000 {} with
  | .ok paths => .inr paths.length
  | .error why => .inl why

example : answer (forks 5 [0]) = .inr 32 := by native_decide
-- `CALLVALUE JUMP`: nobody knows where that goes
example : answer (forks 60 [0x34,0x56]) = .inl "pc 721: symbolic jump target" := by native_decide

/-! A loop without an end gets an answer too, within a second. -/

def circles (code : Hence.EVM.Bytes) : Bool :=
  match Exec.listed (.ofBytes code) Verify.fuel {} with
  | .ok _ => false
  | .error why => (why.splitOn s!"a path takes more than {Verify.fuel} steps").length = 2

-- behind 60 branches, back to 0x02d0 = 720
example : circles (forks 60 [0x5b,0x61,0x02,0xd0,0x56]) = true := by native_decide
-- `for (i = 0; ; i += 32) mstore(i, i)`
example : circles [0x5f,0x5b,0x80,0x80,0x52,0x60,32,0x01,0x60,1,0x56] = true := by native_decide
-- `for (i = 0; calldataload(i) == 0; i += 32) {}`, which ends in every transaction, but not for a reader of the code
example : circles [0x5f,0x5b,0x80,0x35,0x60,14,0x57,0x60,32,0x01,0x60,1,0x56,0x00,0x5b,0x00] = true := by native_decide
-- `do x = sload(keccak(x)) while (x != 0)`, whose steps get dearer with every round. Even a million steps would be allowed here, but
-- not their price.
example : (match Exec.spare (.ofBytes [0x5f,0x5b,0x5f,0x52,0x60,32,0x5f,0x20,0x54,0x80,0x60,1,0x57,0x00]) (10^6) Exec.patience (Exec.crowd+1) false [] {} with
    | .error why => why.endsWith "step limit" | .ok _ => false) = true := by native_decide
