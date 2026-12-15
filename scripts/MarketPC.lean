import Lean

/-! Read-only source locations for market_pc.py. Elaborate the original proof files so
    unrelated numbers, projections, list literals, strings and comments stay opaque. -/
open Lean Elab

private abbrev Sites := List (String × Syntax)

private def tailSite (xs : Syntax) : Sites :=
  if xs.getNumArgs == 3 && xs[0].getAtomVal == "[" then
    xs[1].getArgs.back?.toList.map ("tail", ·)
  else []

private def fieldSite (e : Expr) (s : Syntax) : Sites :=
  if e.isAppOf `FormalEVM.EVM.Frame.pc then [("pc", s)]
  else if e.isAppOf `FormalEVM.EVM.Frame.stack then tailSite s
  else []

/-- Match arguments against the declaration, never against the spelling at the
    use site. Only accept straightforward positional or explicit named arguments. -/
private def argSites (env : Environment) (name : Name) (args : Array Syntax) : Sites := Id.run do
  let ns := privateToUserName name
  unless (`FormalEVM.World.Execution).isPrefixOf ns || (`FormalEVM.Market).isPrefixOf ns do return []
  let some decl := env.find? name | return []
  let mut ty := decl.type
  let mut process := false
  let mut positional := 0
  let mut sites := []
  let named := args.filter (·.isOfKind ``Lean.Parser.Term.namedArgument)
  while ty.isForall do
    let key := ty.bindingName!
    let dom := ty.bindingDomain!
    if dom.isConstOf `FormalEVM.World.Execution.Process then process := true
    let arg := if named.isEmpty && ty.binderInfo.isExplicit then args[positional]?
      else (named.find? (fun a => a[1].getId == key)).map (·[3])
    if ty.binderInfo.isExplicit then positional := positional + 1
    ty := ty.bindingBody!
    let some s := arg | continue
    if dom.isConstOf ``Nat && (`FormalEVM.World.Execution).isPrefixOf ns then
      if key == `pc || (ns == `FormalEVM.World.Execution.Gate.back && key == `ret) then
        sites := ("pc", s) :: sites
      if key == `reject then sites := ("jump", s) :: sites
    if process && [`xs, `rest, `stack, `tail].contains key then
      if dom.isAppOf ``List && dom.appArg!.isConstOf ``Nat then
        sites := tailSite s ++ sites
  return sites

private def sites (env : Environment) (e : Expr) (s : Syntax) : Sites := Id.run do
  let some name := e.getAppFn.constName? | return []
  if name == `FormalEVM.EVM.Frame.mk && s.isOfKind ``Lean.Parser.Term.anonymousCtor then
    return ("pc", s[1][0]) :: tailSite s[1][2]
  if name == ``Eq && s.getNumArgs == 3 && s[1].getAtomVal == "=" then
    let #[_, lhs, rhs] := e.getAppArgs | return []
    return fieldSite lhs s[2] ++ fieldSite rhs s[0]
  if name == ``Membership.mem && s.getNumArgs == 3 && s[1].getAtomVal == "∈" then
    if e.getAppArgs.any fun x => x.isAppOf `FormalEVM.EVM.jumpdests &&
        x.appArg!.isConstOf `FormalEVM.Market.code then
      return [("jump", s[0])]
  if name == ``GetElem?.getElem? && s.getNumArgs >= 5 && s[2].getAtomVal == "[" &&
      e.getAppArgs.any (·.isConstOf `FormalEVM.Market.code) then
    return [("pc", s[3])]
  if s.isOfKind ``Lean.Parser.Term.app then
    let args := s[1].getArgs
    if name == `FormalEVM.EVM.Frame.mk && args.size == 3 then
      return ("pc", args[0]!) :: tailSite args[1]!
    if args.any fun x => x.isNatLit?.isSome || x.getNumArgs == 3 && x[0].getAtomVal == "[" ||
        x.isOfKind ``Lean.Parser.Term.namedArgument then
      return argSites env name args
  return []

-- A literal pushed immediately before JUMP or JUMPI is the destination.
-- Other pushes may be constants or continuations. Leave those unchanged.
private def walkSites (s : Syntax) : Sites := Id.run do
  unless s.isOfKind `FormalEVM.Market.tacticWalk_ do return []
  let ops := s[1].getArgs
  let mut out := []
  for i in [:ops.size - 2] do
    let push := ops[i]!
    let jump := ops[i+2]!
    if push.isOfKind ``Lean.Parser.Term.app && [`push1, `push2].contains push[0].getId &&
        push[1].getNumArgs == 1 && jump.isIdent && [`jump, `branch].contains jump.getId then
      out := ("jump", push[1][0]) :: out
  return out

def main (args : List String) : IO Unit := do
  let repair := args.head? == some "--repair"
  let [file] := (if repair then args.drop 1 else args)
    | throw (IO.userError "expected one Lean source path")
  initSearchPath (← findSysroot)
  let ctx := Parser.mkInputContext (← IO.FS.readFile file) file
  let (header, ps, msg) ← Parser.parseHeader ctx
  -- As in the Lean frontend, load each source in a fresh process so that
  -- imported notation and elaborators are initialized exactly once.
  unsafe enableInitializersExecution
  let (env, msg) ← processHeader header {} msg ctx
  if msg.hasErrors then
    for m in msg.toList do
      if m.severity == .error then IO.eprintln (← m.toString)
    throw (IO.userError "build the module's imports first")
  let result ← IO.processCommands ctx ps (Command.mkState env msg {})
  -- In repair mode a proof can have unsolved goals after its dependencies
  -- move. The caller must elaborate the edited source strictly before writing.
  if !repair && result.commandState.messages.hasErrors then
    for m in result.commandState.messages.toList do
      if m.severity == .error then IO.eprintln (← m.toString)
    throw (IO.userError "elaboration failed")
  for tree in result.commandState.infoState.trees do
    let rows := tree.foldInfo (init := []) fun ctx i rows =>
      match i with
      | .ofTermInfo t => sites ctx.env t.expr t.stx ++ rows
      | .ofTacticInfo t => walkSites t.stx ++ rows
      | _ => rows
    for (kind, stx) in rows do
      let some n := stx.isNatLit? | continue
      let some p := stx.getPos? (canonicalOnly := true) | continue
      let some q := stx.getTailPos? (canonicalOnly := true) | continue
      if q.byteIdx == p.byteIdx + (toString n).length then
        IO.println s!"{kind} {p.byteIdx} {n}"
