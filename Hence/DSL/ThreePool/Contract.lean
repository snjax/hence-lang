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

("trades", api (s, msg) {
  external exchange(i: int128, j: int128, dx: uint256, minimum: uint256) => do
    require (!s.killed)
    let i ← index i 3
    let j ← index j 3
    require (i ≠ j)
    let amp ← s.amp msg.time
    let received ← s.collect msg i dx
    let (dy,admin) ← exchange s.balances amp s.fee s.adminFee i j received
    insist (dy ≥ minimum) "Exchange resulted in fewer coins than expected"
    let incoming ← add (s.balances.get i) received
    let outgoing ← sub (← sub (s.balances.get j) dy) admin
    s.pay msg j dy
    emit {s with balances := (s.balances.set i incoming).set j outgoing}
      Events.swap [msg.sender,i,dx,j,dy]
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
}),

("singleWithdrawal", api (s, msg) {
  external remove_liquidity_one_coin(shares: uint256, i: int128, minimum: uint256) => do
    require (!s.killed)
    let i ← index i 3
    let (dy,fee) ← s.one msg shares i
    insist (dy ≥ minimum) "Not enough coins removed"
    let n ← sub (s.balances.get i) (← add dy (← charge fee s.adminFee))
    s.redeem msg shares
    s.pay msg i dy
    emit {s with balances := s.balances.set i n} Events.withdrawOne [msg.sender,shares,dy]
}),

("amplification", api (s, msg) {
  external ramp_A(target: uint256, untilTime: uint256) => do
    require (msg.sender = s.owner)
    require (msg.time ≥ (← add s.initialTime day))
    require (untilTime ≥ (← add msg.time day))
    let current ← s.amp msg.time
    require (0 < target ∧ target < 10^6)
    if current ≤ target then require (target ≤ (← mul current 10))
    else require (current ≤ (← mul target 10))
    emit {s with initialA := current, futureA := target,
                 initialTime := msg.time, futureTime := untilTime}
      Events.ramp [current,target,msg.time,untilTime]

  external stop_ramp_A() => do
    require (msg.sender = s.owner)
    let current ← s.amp msg.time
    emit {s with initialA := current, futureA := current,
                 initialTime := msg.time, futureTime := msg.time}
      Events.stop [current,msg.time]
})]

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
    fun underlying s msg i j dx => s.quote msg i j dx underlying⟩,
   ⟨"currentAmp", [], [], .uint, fun s msg => show Flow Nat from do return ← s.amp msg.time⟩]

def collections : List (Projection.Indexed Pool) :=
  [⟨"coins",.address,3,fun s => s.coins.get⟩, ⟨"balances",.uint,3,fun s => s.balances.get⟩]

def publicFields : List (Projection Pool) :=
  [⟨"killDeadline", .uint, Pool.killDeadline, none⟩,
   ⟨"killed", .bool, fun s => if s.killed then 1 else 0, some fun s v => {s with killed := v == 1}⟩,
   ⟨"token", .address, Pool.token, none⟩,
   ⟨"owner", .address, Pool.owner, some fun s v => {s with owner := v}⟩,
   ⟨"fee", .uint, Pool.fee, some fun s v => {s with fee := v}⟩,
   ⟨"adminFee", .uint, Pool.adminFee, some fun s v => {s with adminFee := v}⟩,
   ⟨"initialA", .uint, Pool.initialA, none⟩,
   ⟨"futureA", .uint, Pool.futureA, none⟩,
   ⟨"initialTime", .uint, Pool.initialTime, none⟩,
   ⟨"futureTime", .uint, Pool.futureTime, none⟩,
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

-- Keep addition abstract when checking the normalized table. This avoids
-- reducing open additions by recursion on a large delay. The exported
-- parser and implementation both instantiate it with checked addition.
def parsePublic (add : Nat → Nat → Option Nat) (tokens : Source.Tokens) :
    Except String (Projection.Extension Pool) := do
  let "contract" :: "ThreePool" :: "{" :: rest := tokens
    | throw "expected contract ThreePool"
  -- The shared module has its own bytes. The user extension keeps the 16-method budget.
  Projection.resolve publicFields [] Events.builtins rest collections
    (methodLimit := rest.length) (blocks := coreBlocks) (library := pricing) (series := series)
    (policy := some ⟨[("adminDelay",governance.adminDelay),
      ("maxFee",governance.maxFee),("maxAdminFee",governance.maxAdminFee)],add⟩)

def publicFor := parsePublic Checked.add
def symbolicAPI (add : Nat → Nat → Option Nat) :=
  (parsePublic add publicTokens).toOption.get (by rfl)
def publicAPI := symbolicAPI Checked.add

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
  let rows ← (← DSL.StaticList.elements ds).mapM fun e => do
    let row ← withCanUnfoldPred (fun cfg info =>
        if [``DSL.Fixed.action, ``DSL.Fixed.query, ``DSL.Fixed.Projection.Publish.endpoint,
            ``DSL.Fixed.Projection.Series.endpoint].contains info.name
        then pure false else canUnfoldDefault cfg info)
      (whnf e)
    -- Unroll the bounded traversal once. Keep peer calls symbolic for
    -- inference, and represent indices as ordinary Lean numerals for replay.
    if row.isAppOf ``DSL.Fixed.Projection.Series.endpoint then
      let keep := [``DSL.Fixed.action, ``DSL.Fixed.require, ``LE.le, ``LT.lt, ``GT.gt, ``Eq,
        ``ite, ``Bind.bind, ``Pure.pure, ``DSL.Fixed.Context.sender,
        ``Pool.surplus, ``Pool.funds, ``Pool.pay]
      let body ← withCanUnfoldPred (fun cfg info =>
        if keep.contains info.name then pure false else canUnfoldDefault cfg info)
        (reduce row (skipTypes := false))
      return body.replace fun e => match e with
        | .lit (.natVal n) => some (mkNatLit n)
        | _ => none
    if row.isAppOf ``DSL.Fixed.Projection.Publish.endpoint then
      let keep := [``LE.le, ``LT.lt, ``Eq, ``DSL.Fixed.require, ``DSL.Fixed.action,
        ``Bind.bind, ``Pure.pure, ``liftM, ``DSL.Checked.add,
        ``DSL.Fixed.Context.sender, ``DSL.Fixed.Context.time]
      let body ← withCanUnfoldPred (fun cfg info =>
        if keep.contains info.name then pure false else canUnfoldDefault cfg info)
        (reduce row (skipTypes := false))
      -- The operation is a parameter here. Use the same numeral syntax
      -- as the bytecode traces before instantiating it with Checked.add.
      -- Otherwise equality can unfold an open sum once per unit of delay.
      let body := body.replace fun e => do
        guard (e.isApp && e.getAppFn.isFVar && e.getAppNumArgs == 2 && e.getAppArgs.any (·.isLit))
        return mkAppN e.getAppFn (e.getAppArgs.map fun arg => match arg with
          | .lit (.natVal n) => mkNatLit n
          | _ => arg)
      -- Reduction skips instances. Rebuild the decision procedure from
      -- the normalized predicate to keep argument projections in sync.
      return ← Meta.transform body (pre := fun e => do
        if e.isAppOfArity ``DSL.Fixed.require 2 then
          let inst ← synthInstance (mkApp (mkConst ``Decidable) e.appFn!.appArg!)
          return .done (mkApp e.appFn! inst)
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

def symbolicMethods (add : Nat → Nat → Option Nat) := local_endpoints% (symbolicAPI add).methods
theorem symbolicCorrect (add : Nat → Nat → Option Nat) :
    symbolicMethods add = (symbolicAPI add).methods := rfl
def baseMethods := symbolicMethods Checked.add

def PublicRealized (raw : List Nat) : Prop :=
  ∃ tokens ext, (Source.tokenize raw).toOption = some tokens ∧
    (publicFor tokens).toOption = some ext ∧ ext.events = [] ∧
    baseMethods = ext.methods

theorem publicRealized : PublicRealized publicBytes :=
  ⟨publicTokens, publicAPI, publicLexed,
    (Option.some_get (x := (publicFor publicTokens).toOption) (by rfl)).symm,
    rfl, symbolicCorrect Checked.add⟩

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
