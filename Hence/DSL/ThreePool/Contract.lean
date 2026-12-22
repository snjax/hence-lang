import Lean.Meta.Reduce
import Lean.Meta.Transform
import Hence.DSL.StaticList
import Hence.DSL.Fixed.Projection
import Hence.DSL.ThreePool.Assets

namespace Hence.DSL.ThreePool
open Fixed Math
open scoped Fixed

def day : Nat := 86400

def governance : Governance := by_elab
  match governanceFor ruleBytes with
  | .ok g => return Lean.toExpr g
  | .error reason => Lean.throwError reason

-- Public.hence chooses where each block appears in the ABI.
def coreBlocks : Projection.Blocks Pool := [
("deposits", api (s, msg) {
  external add_liquidity(amounts: uint256[3], minimum: uint256) => do
    require (!s.killed)
    let rate ← lpRate s.fee
    let amp ← s.amp msg.time
    let supply ← s.supply
    let d0 ← if supply = 0 then some 0 else getD_mem s.balances amp
    let amounts := triple amounts
    let balances ← each fun i => do
      let n := amounts.get i
      require (supply ≠ 0 ∨ n > 0)
      let received ← if n = 0 then pure 0 else s.collect msg i n
      return ← add (s.balances.get i) received
    let net ← mint s.balances balances amp rate s.adminFee supply d0
    insist (net.shares ≥ minimum) "Slippage screwed you"
    s.issue msg net.shares
    let total ← add supply net.shares
    emit {s with balances := net.reserves} Events.deposit
      ([msg.sender] ++ words amounts ++ words net.fees ++ [net.invariant,total])
}),

("withdrawals", api (s, msg) {
  external remove_liquidity(shares: uint256, minima: uint256[3]) => do
    let supply ← s.supply
    let amounts ← each fun i => do
      let reserve := s.balances.get i
      let n ← mulDiv reserve shares supply
      insist (n ≥ (triple minima).get i) "Withdrawal resulted in fewer coins than expected"
      require (n ≤ reserve)
      s.pay msg i n
      return n
    let balances ← zipCoins sub s.balances amounts
    s.redeem msg shares
    let total ← sub supply shares
    emit {s with balances} Events.withdraw ([msg.sender] ++ words amounts ++ [0,0,0,total])

  external remove_liquidity_imbalance(amounts: uint256[3], maximum: uint256) => do
    require (!s.killed)
    let amounts := triple amounts
    let supply ← s.supply
    let net ← burn s.balances amounts (← s.amp msg.time) s.fee s.adminFee supply
    insist (net.shares ≤ maximum) "Slippage screwed you"
    s.redeem msg net.shares
    allCoins fun i => do
      if amounts.get i ≠ 0 then s.pay msg i (amounts.get i)
    let total ← sub supply net.shares
    emit {s with balances := net.reserves} Events.imbalance
      ([msg.sender] ++ words amounts ++ words net.fees ++ [net.invariant,total])
})]

-- Verify normalization parametrically so it cannot unfold the pricing
-- recursion on symbolic input. The exported model instantiates it below.
abbrev Price := Math.Triple → Nat → Nat → Nat → Nat → Nat → Nat → Option (Nat × Nat)

def indexedActions (price : Price) : Projection.Actions Pool where
  column := "balances"
  put := fun s i n => {s with balances := s.balances.set i n}
  disabled := "killed"
  values := ["adminFee"]
  calls := [
    ⟨"collect", [.key,.amount], .word, Pool.collect⟩,
    ⟨"price", [.amount,.key,.key,.amount], .pair, fun s _ amp i j n =>
      show Flow (Nat × Nat) from liftM (price s.balances amp s.fee s.adminFee i j n)⟩,
    ⟨"withdrawal", [.amount,.key], .pair, Pool.one⟩,
    ⟨"charge", [.amount,.amount], .word, fun _ _ n k => show Flow Nat from liftM (Math.charge n k)⟩,
    ⟨"redeem", [.amount], .unit, Pool.redeem⟩,
    ⟨"pay", [.key,.amount], .unit, Pool.pay⟩]

def series : List (Projection.Series Pool) :=
  [⟨"coins", [("adminBalance",Pool.surplus),("funds",Pool.funds)], [("pay",Pool.pay)],
    [⟨"balances", Math.Triple, Pool.balances, Math.Triple.set, fun s xs => {s with balances := xs}⟩]⟩]

def pricing : List (Projection.LibraryView Pool) :=
  [⟨"virtualPrice", [], [], .uint, fun s msg => show Flow Nat from do
      let d ← getD_mem s.balances (← s.amp msg.time)
      return ← mulDiv d precision (← s.supply)⟩,
   ⟨"liquidityQuote", [.vector .uint 3,.scalar .bool], [], .uint,
    fun s msg amounts deposit => show Flow Nat from do
      let (d0,d1) ← estimate s.balances (triple amounts) (← s.amp msg.time) deposit
      return ← lpQuote d0 d1 (← s.supply) deposit⟩,
   ⟨"withdrawalQuote", [.scalar .uint,.scalar .int128], [], .uint,
    fun s msg shares i => show Flow Nat from do
      return (← s.one msg shares (← index i 3)).1⟩,
   ⟨"adminBalance", [.scalar .uint], [], .uint, fun s msg i => s.surplus msg i⟩,
   ⟨"quote", [.scalar .int128,.scalar .int128,.scalar .uint], [.scalar .bool], .uint,
    fun underlying s msg i j dx => s.quote msg i j dx underlying⟩]

def collections : List (Projection.Indexed Pool) :=
  [⟨"coins",.address,3,fun s => s.coins.get⟩, ⟨"balances",.uint,3,fun s => s.balances.get⟩]

def publicFields : List (Projection Pool) :=
  [⟨"killDeadline", .uint, Pool.killDeadline, none⟩,
   ⟨"killed", .bool, Pool.killed, some fun s v => {s with killed := v == 1}⟩,
   ⟨"token", .address, Pool.token, none⟩,
   ⟨"owner", .address, Pool.owner, some fun s v => {s with owner := v}⟩,
   ⟨"fee", .uint, Pool.fee, some fun s v => {s with fee := v}⟩,
   ⟨"adminFee", .uint, Pool.adminFee, some fun s v => {s with adminFee := v}⟩,
   ⟨"initialA", .uint, Pool.initialA, some fun s v => {s with initialA := v}⟩,
   ⟨"futureA", .uint, Pool.futureA, some fun s v => {s with futureA := v}⟩,
   ⟨"initialTime", .uint, Pool.initialTime, some fun s v => {s with initialTime := v}⟩,
   ⟨"futureTime", .uint, Pool.futureTime, some fun s v => {s with futureTime := v}⟩,
   ⟨"feeDeadline", .uint, Pool.feeDeadline, some fun s d => {s with feeDeadline := d}⟩,
   ⟨"ownerDeadline", .uint, Pool.ownerDeadline, some fun s d => {s with ownerDeadline := d}⟩,
   ⟨"futureFee", .uint, Pool.futureFee, some fun s v => {s with futureFee := v}⟩,
   ⟨"futureAdminFee", .uint, Pool.futureAdminFee, some fun s v => {s with futureAdminFee := v}⟩,
   ⟨"futureOwner", .address, Pool.futureOwner, some fun s v => {s with futureOwner := v}⟩]

-- Only the shared module can activate proposals. Projects may cancel or
-- extend a deadline and control the pause flag as before.
def projections : List (Projection Pool) :=
  publicFields.map fun v =>
    if ["killed","feeDeadline","ownerDeadline"].contains v.field then v else {v with write := none}

def sourceTail (raw : List Nat) := Checked.Scale.remaining raw "ThreePool" "lpRate"

set_option maxRecDepth 64000
set_option maxHeartbeats 16000000

-- Freeze tokenization once. Lean checks both the bytes and the resulting endpoints.
def publicBytes : List Nat := by_elab
  return Lean.toExpr ((include_str "Public.hence").toUTF8.data.toList.map UInt8.toNat)

def publicTokens : Source.Tokens := by_elab
  match Source.tokenize publicBytes with
  | .ok tokens => return Lean.toExpr tokens
  | .error reason => throwError "{reason}"

theorem publicLexed : (Source.tokenize publicBytes).toOption = some publicTokens :=
  by decide +kernel

-- Keep pricing and addition abstract when checking the normalized table.
-- This avoids evaluating the solver and recursing on a large delay.
-- publicRealized instantiates both functions with the checked model.
def parsePublic (price : Price) (add : Nat → Nat → Option Nat) (tokens : Source.Tokens) :
    Except String (Projection.Extension Pool) := do
  let "contract" :: "ThreePool" :: "{" :: rest := tokens
    | throw "expected contract ThreePool"
  -- The shared module has its own bytes. The user extension keeps the 16-method budget.
  Projection.resolve publicFields [] Events.builtins rest collections
    (methodLimit := rest.length) (blocks := coreBlocks) (library := pricing) (series := series)
    (actions := some (indexedActions price))
    (policy := some ⟨[("adminDelay",governance.adminDelay),
      ("maxFee",governance.maxFee),("maxAdminFee",governance.maxAdminFee),
      ("minRampTime",day),("maxAmp",10^6),("maxAmpChange",10)],add,
      [("currentAmp",fun s msg => s.amp msg.time)]⟩)

def publicFor := parsePublic Math.exchange Checked.add
def symbolicAPI (price : Price) (add : Nat → Nat → Option Nat) :=
  (parsePublic price add publicTokens).toOption.get (by rfl)
def publicAPI := symbolicAPI Math.exchange Checked.add

-- Reduce header projections once so unchanged methods share terms across
-- edits. Expose scalar updates to inference while keeping their tests,
-- checked operations and control flow intact.
-- In publicRealized, the kernel checks the whole list against the parser.
open Lean Meta Elab in
elab "local_endpoints% " table:term : term => do
  let ds ← Term.elabTerm table none
  Term.synthesizeSyntheticMVarsNoPostponing
  let ds ← instantiateMVars ds
  let ty ← whnf (← inferType ds)
  let normalizeGuards := fun body => Meta.transform body (pre := fun e => do
    -- Bind has an implicit result type. Erase the library tag here so
    -- structural rules see the same binder as a handwritten endpoint.
    if e.isAppOfArity ``DSL.Fixed.IndexedAction.Output.type 1 then return .done (← whnf e)
    -- Reduction skips instance arguments. Rebuild the decidable instance
    -- from the normalized predicate and preserve any error message.
    let reason := e.isAppOfArity ``DSL.Fixed.insist 3
    if e.isAppOfArity ``DSL.Fixed.require 2 || reason then
      let test := if reason then e.appFn!.appFn! else e.appFn!
      let inst ← synthInstance (mkApp (mkConst ``Decidable) test.appArg!)
      let call := mkApp test inst
      return .done (if reason then mkApp call e.appArg! else call)
    return .continue)
  let rows ← (← DSL.StaticList.elements ds).mapM fun e => do
    let row ← withCanUnfoldPred (fun cfg info =>
        if [``DSL.Fixed.action, ``DSL.Fixed.query, ``DSL.Fixed.Projection.Publish.endpoint,
            ``DSL.Fixed.Projection.Series.endpoint, ``DSL.Fixed.IndexedAction.endpoint].contains info.name
        then pure false else canUnfoldDefault cfg info)
      (whnf e)
    if row.isAppOf ``DSL.Fixed.IndexedAction.endpoint then
      let keep := [``DSL.Fixed.action, ``DSL.Fixed.require, ``DSL.Fixed.insist, ``DSL.Fixed.index,
        ``Bind.bind, ``Pure.pure, ``liftM, ``Eq, ``Ne, ``GE.ge, ``Bool.not,
        ``DSL.Fixed.Context.sender, ``DSL.Fixed.Context.time, ``Pool.killed, ``Pool.amp,
        ``Pool.collect, ``Pool.one, ``Pool.pay, ``Pool.redeem, ``Pool.balances,
        ``Pool.adminFee, ``Pool.fee, ``Math.Triple.get, ``Math.Triple.set,
        ``Math.charge, ``DSL.Checked.add, ``DSL.Checked.sub, ``Events.swap, ``Events.withdrawOne]
      let body ← withCanUnfoldPred (fun cfg info =>
        if keep.contains info.name then pure false else canUnfoldDefault cfg info)
        (reduce row (skipTypes := false))
      let body := body.replace fun e => match e with
        | .lit (.natVal n) => some (mkNatLit n)
        | _ => none
      return ← normalizeGuards body
    -- Unroll the bounded traversal once. Keep peer calls symbolic for
    -- inference, and represent indices as ordinary Lean numerals for replay.
    if row.isAppOf ``DSL.Fixed.Projection.Series.endpoint then
      let keep := [``DSL.Fixed.action, ``DSL.Fixed.require, ``LE.le, ``LT.lt, ``GT.gt, ``Eq,
        ``ite, ``Bind.bind, ``Pure.pure, ``DSL.Fixed.Context.sender,
        ``Pool.surplus, ``Pool.funds, ``Pool.pay]
      let body ← withCanUnfoldPred (fun cfg info =>
        if keep.contains info.name then pure false else canUnfoldDefault cfg info)
        (reduce row (skipTypes := false))
      return ← normalizeGuards (body.replace fun e => match e with
        | .lit (.natVal n) => some (mkNatLit n)
        | _ => none)
    if row.isAppOf ``DSL.Fixed.Projection.Publish.endpoint then
      let keep := [``LE.le, ``LT.lt, ``Eq, ``DSL.Fixed.require, ``DSL.Fixed.action,
        ``Bind.bind, ``Pure.pure, ``liftM, ``DSL.Checked.add, ``DSL.Checked.mul,
        ``Pool.amp, ``DSL.Fixed.Projection.Publish.choose,
        ``DSL.Fixed.Context.sender, ``DSL.Fixed.Context.time]
      let body ← withCanUnfoldPred (fun cfg info =>
        if keep.contains info.name then pure false else canUnfoldDefault cfg info)
        (reduce row (skipTypes := false))
      -- Use the same numeral syntax for checked sums and products as in
      -- bytecode traces. Otherwise equality can unfold an open operation
      -- once per unit of the right operand, e.g. a delay in seconds.
      let body := body.replace fun e => do
        guard (e.isApp && (e.getAppFn.isFVar || e.isAppOf ``DSL.Checked.mul) &&
          e.getAppNumArgs == 2 && e.getAppArgs.any (·.isLit))
        return mkAppN e.getAppFn (e.getAppArgs.map fun arg => match arg with
          | .lit (.natVal n) => mkNatLit n
          | _ => arg)
      return ← Meta.transform (← normalizeGuards body) (pre := fun e => do
        -- Expose the branch only after its arguments have normalized.
        if e.isAppOfArity ``DSL.Fixed.Projection.Publish.choose 5 then
          return .continue (← unfoldDefinition? e)
        return .continue)
    let query := row.isAppOfArity ``DSL.Fixed.query 5
    unless query || row.isAppOfArity ``DSL.Fixed.action 4 do return row
    let args := row.getAppArgs
    let mut head := mkApp row.getAppFn args[0]!
    for i in [1:args.size - 1] do
      head := mkApp head (← whnf args[i]!)
    let body := row.appArg!
    if query && body.isAppOf ``DSL.Fixed.applyArgs then
      return mkApp head (← whnf body)
    return mkApp head body
  mkListLit ty.appArg! rows.toList

def symbolicMethods (price : Price) (add : Nat → Nat → Option Nat) := local_endpoints% (symbolicAPI price add).methods
theorem symbolicCorrect (price : Price) (add : Nat → Nat → Option Nat) :
    symbolicMethods price add = (symbolicAPI price add).methods := rfl
def baseMethods := symbolicMethods Math.exchange Checked.add

def PublicRealized (raw : List Nat) : Prop :=
  ∃ tokens ext, (Source.tokenize raw).toOption = some tokens ∧
    (publicFor tokens).toOption = some ext ∧ ext.events = [] ∧
    baseMethods = ext.methods

theorem publicRealized : PublicRealized publicBytes :=
  ⟨publicTokens, publicAPI, publicLexed,
    (Option.some_get (x := (publicFor publicTokens).toOption) (by rfl)).symm,
    rfl, symbolicCorrect Math.exchange Checked.add⟩

def extensionFor (raw : List Nat) :=
  (sourceTail raw).bind fun ts => Projection.resolve projections baseMethods Events.builtins ts collections

def interfaceFor (raw : List Nat) : Except String Fixed.Interface := do
  let ext ← extensionFor raw
  return Fixed.Interface.mk init.inputs ((baseMethods ++ ext.methods).map Endpoint.header)
    (Events.builtins ++ ext.events)

def extension := (extensionFor ruleBytes).toOption.get (by decide +kernel)

def methods := static_list% (baseMethods ++ (local_endpoints% extension.methods))

def Events.all := static_list% (Events.builtins ++ extension.events)

def abi : Fixed.Interface := ⟨init.inputs,methods.map (·.header),Events.all⟩

theorem valid : abi.valid = true := by decide +kernel

end Hence.DSL.ThreePool
