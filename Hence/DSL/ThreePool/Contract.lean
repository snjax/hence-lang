import Lean.Elab.Deriving.ToExpr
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

abbrev LiquidityFn := Triple → Nat → Option Nat
abbrev MintFn := Triple → Triple → Nat → Nat → Nat → Nat → Nat → Option Math.Change
abbrev BurnFn := Triple → Triple → Nat → Nat → Nat → Nat → Option Math.Change

def vectors (inv : LiquidityFn) (mintFn : MintFn) (burnFn : BurnFn) : VectorAction.Library Pool where
  width := 3
  V := Math.Triple
  R := Math.Change
  domain := "coins"
  column := "balances"
  get := Pool.balances
  put := fun s xs => {s with balances := xs}
  atIndex := Math.Triple.get
  decode := triple
  encode := DSL.ThreePool.words
  zero := zeros
  subtract := Math.zipCoins Checked.sub
  gather := each
  visit := allCoins
  flags := [("killed",Pool.killed)]
  words := [("fee",Pool.fee),("adminFee",Pool.adminFee)]
  scalars := [("shares",Math.Change.shares),("invariant",Math.Change.invariant)]
  vectors := [("fees",Math.Change.fees),("reserves",Math.Change.reserves)]
  ops := [
    ("issue", .effect [.word] Pool.issue),
    ("collect", .read [.index,.word] Pool.collect),
    ("currentAmp", .read [] fun s msg => liftM (s.amp msg.time)),
    ("lpRate", .read [.word] fun _ _ fee => liftM (Math.lpRate fee)),
    ("liquidity", .read [.vec,.word] fun _ _ xs a => liftM (inv xs a)),
    ("mint", .change [.vec,.vec,.word,.word,.word,.word,.word] mintFn),
    ("burn", .change [.vec,.vec,.word,.word,.word,.word] burnFn),
    ("totalSupply", .read [] (fun s _ => s.supply)),
    ("redeem", .effect [.word] Pool.redeem),
    ("pay", .effect [.index,.word] Pool.pay),
    ("mulDiv", .read [.word,.word,.word] (fun _ _ x y d => liftM (Math.mulDiv x y d)))]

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

-- Freeze the declarations before specializing any method. Repeating the
-- event parser under each symbolic lambda makes reduction expensive.
namespace Events
deriving instance Lean.ToExpr for Fixed.Atom
deriving instance Lean.ToExpr for Fixed.Field
deriving instance Lean.ToExpr for Fixed.Event

def split (tokens : Source.Tokens) : Except String (List Fixed.Event × Source.Tokens) := do
  let "contract" :: "ThreePool" :: "{" :: rest := tokens
    | throw "expected contract ThreePool"
  Projection.Wire.declarations (rest.length+1) rest

def parsed : List Fixed.Event × Source.Tokens := by_elab
  match split publicTokens with
  | .ok parts => return Lean.toExpr parts
  | .error reason => throwError "{reason}"

theorem parsed_ok : (split publicTokens).toOption = some parsed := by decide +kernel

def builtins := parsed.1
end Events

def entries (price : Price) (add : Nat → Nat → Option Nat)
    (inv : LiquidityFn) (mintFn : MintFn) (burnFn : BurnFn)
    (parts : List Fixed.Event × Source.Tokens) : Except String (Projection.Extension Pool) := do
  let (events,rest) := parts
  -- The shared module has its own bytes. The user extension keeps the 16-method budget.
  let ext ← Projection.resolve publicFields [] events rest collections
    (methodLimit := rest.length) (library := pricing) (series := series)
    (actions := some (indexedActions price))
    (vectors := some (vectors inv mintFn burnFn))
    (policy := some ⟨[("adminDelay",governance.adminDelay),
      ("maxFee",governance.maxFee),("maxAdminFee",governance.maxAdminFee),
      ("minRampTime",day),("maxAmp",10^6),("maxAmpChange",10)],add,
      [("currentAmp",fun s msg => s.amp msg.time)]⟩)

  return ⟨ext.methods,events⟩

def parsePublic (price : Price) (add : Nat → Nat → Option Nat)
    (inv : LiquidityFn) (mintFn : MintFn) (burnFn : BurnFn) (tokens : Source.Tokens) :
    Except String (Projection.Extension Pool) :=
  (Events.split tokens).bind (entries price add inv mintFn burnFn)

def publicFor := parsePublic Math.exchange Checked.add getD_mem mint burn

section
variable (price : Price) (add : Nat → Nat → Option Nat) (inv : LiquidityFn)
    (mintFn : MintFn) (burnFn : BurnFn)
def symbolicAPI := (entries price add inv mintFn burnFn Events.parsed).toOption.get (by rfl)

open Lean in
/-- Bound the continuation tree seen by inference. A zero shortcut expands
    into two binds which both contain the rest of the action. Do this while
    both branches still share one continuation. -/
private def vectorCost (e : Lean.Expr) : Nat :=
  match e with
  | .app f a =>
    if e.isAppOfArity ``VectorAction.onZero 4 then 1 + vectorCost f + 2 * vectorCost a
    else if e.isAppOfArity ``Bind.bind 6 then 1 + vectorCost f + vectorCost a
    else if e.isAppOfArity ``Pure.pure 4 then 1
    else vectorCost f + vectorCost a
  | .mdata _ body | .lam _ _ body _ | .proj _ _ body => vectorCost body
  | .letE _ _ v body _ => vectorCost v + vectorCost body
  | _ => 0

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
            ``DSL.Fixed.Projection.Series.endpoint, ``DSL.Fixed.IndexedAction.endpoint,
            ``DSL.Fixed.VectorAction.endpoint].contains info.name
        then pure false else canUnfoldDefault cfg info)
      (whnf e)
    if row.isAppOf ``DSL.Fixed.IndexedAction.endpoint then
      let keep := [``DSL.Fixed.action, ``DSL.Fixed.require, ``DSL.Fixed.insist, ``DSL.Fixed.index,
        ``Bind.bind, ``Pure.pure, ``liftM, ``Eq, ``Ne, ``GE.ge, ``LT.lt, ``Bool.not,
        ``DSL.Fixed.Context.sender, ``DSL.Fixed.Context.time, ``Pool.killed, ``Pool.amp,
        ``Pool.collect, ``Pool.one, ``Pool.pay, ``Pool.redeem, ``Pool.balances,
        ``Pool.adminFee, ``Pool.fee, ``Math.Triple.get, ``Math.Triple.set,
        ``Math.charge, ``DSL.Checked.add, ``DSL.Checked.sub, ``DSL.Fixed.Event.named]
      let body ← withCanUnfoldPred (fun cfg info =>
        if keep.contains info.name then pure false else canUnfoldDefault cfg info)
        (reduce row (skipTypes := false))
      let body := body.replace fun e => match e with
        | .lit (.natVal n) => some (mkNatLit n)
        | _ => none
      return ← normalizeGuards body
    -- Expose the individual binds and conditionals for the existing call
    -- inference rules. The kernel checks the entire result below.
    if row.isAppOf ``VectorAction.endpoint then
      let core ← withCanUnfoldPred (fun cfg info =>
        if info.name == ``DSL.Fixed.action then pure false else canUnfoldDefault cfg info) (whnf row)
      let keep := [``DSL.Fixed.action, ``DSL.Fixed.require, ``DSL.Fixed.insist, ``LE.le, ``LT.lt,
        ``ite, ``Bool.not, ``Or, ``Ne, ``Not, ``Pool.amp, ``Pool.collect, ``Pool.issue, ``allCoins,
        ``Math.mint, ``Math.burn, ``Math.lpRate, ``Math.getD_mem, ``DSL.Checked.add,
        ``DSL.Fixed.Context.time, ``GT.gt, ``GE.ge, ``Eq, ``Bind.bind, ``Pure.pure, ``liftM, ``DSL.Checked.sub,
        ``Math.mulDiv, ``Math.zipCoins, ``Pool.supply, ``Pool.pay, ``Pool.redeem, ``each,
        ``Math.Triple.get, ``triple, ``words, ``DSL.Fixed.Context.sender,
        ``VectorAction.onZero, ``DSL.Fixed.Event.named, ``Pool.killed, ``Pool.balances, ``Pool.fee, ``Pool.adminFee, ``Math.Change.shares,
        ``Math.Change.invariant, ``Math.Change.reserves, ``Math.Change.fees]
      let r ← withCanUnfoldPred (fun cfg info =>
        if keep.contains info.name then pure false else canUnfoldDefault cfg info)
        (reduce core (skipTypes := false))
      let cost := vectorCost r
      if cost > 2048 then throwError "vector action expands to {cost} continuations (limit 2048)"
      -- Reduction skips instances. Rebuild decisions on the normalized
      -- arguments so an equivalent source edit retains the same term.
      return ← Meta.transform r (pre := fun e => do
        if e.isAppOfArity ``VectorAction.onZero 4 then
          return .continue (← unfoldDefinition? e)
        if e.isAppOf ``VectorAction.Library.V || e.isAppOf ``VectorAction.Library.R then
          return .done (← whnf e)
        if let .lit (.natVal n) := e then return .done (mkNatLit n)
        if e.isAppOfArity ``DSL.Fixed.require 2 || e.isAppOfArity ``DSL.Fixed.insist 3 ||
            e.isAppOfArity ``ite 5 then
          let args := e.getAppArgs
          let p := if e.isAppOf ``ite then 1 else 0
          let inst ← synthInstance (mkApp (mkConst ``Decidable) args[p]!)
          return .continue (some (mkAppN e.getAppFn (args.set! (p + 1) inst)))
        return .continue)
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

def symbolicMethods := local_endpoints% (symbolicAPI price add inv mintFn burnFn).methods
theorem symbolicCorrect :
    symbolicMethods price add inv mintFn burnFn = (symbolicAPI price add inv mintFn burnFn).methods := rfl
end

def publicAPI := symbolicAPI Math.exchange Checked.add getD_mem mint burn
def baseMethods := symbolicMethods Math.exchange Checked.add getD_mem mint burn

theorem publicBound : (publicFor publicTokens).toOption = some publicAPI := by
  have h : Events.split publicTokens = .ok Events.parsed := by
    have e := Events.parsed_ok
    cases h : Events.split publicTokens <;> simp [h,Except.toOption] at e
    exact congrArg Except.ok e
  unfold publicFor parsePublic
  rw [h]
  exact (Option.some_get (x := (entries Math.exchange Checked.add getD_mem mint burn Events.parsed).toOption) (by rfl)).symm

def PublicRealized (raw : List Nat) : Prop :=
  ∃ tokens ext, (Source.tokenize raw).toOption = some tokens ∧
    (publicFor tokens).toOption = some ext ∧ Events.builtins = ext.events ∧
    baseMethods = ext.methods

theorem publicRealized : PublicRealized publicBytes :=
  ⟨publicTokens, publicAPI, publicLexed,
    publicBound,
    rfl, symbolicCorrect Math.exchange Checked.add getD_mem mint burn⟩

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
