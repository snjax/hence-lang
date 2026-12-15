import FormalEVM.DSL.Source.Declarations

/- Standalone, closed contract grammar. A parser success asserts neither
   that the backend accepts the contract nor that bytecode implements it. -/
namespace FormalEVM.DSL.Source

/-- Fixed bytes32 literals use a Nat word internally. Keep their ABI names
    in the translation claim so that a uint256 of equal value cannot replace
    a bytes32 output. The ABI grammar permits them only as results. -/
structure Program where
  contract : Contract
  bytes32Outputs : List String := []
  deriving Repr, DecidableEq

def Program.output (p : Program) (f : Signature) : String :=
  if p.bytes32Outputs.contains f.name then "bytes32" else f.output.abi

private def methodName : Tokens → Except String (String × Tokens)
  | name :: ts => .ok (name,ts)
  | [] => .error "expected a method name"

/-- The imported unit has already passed its own checks. Only its
    explicitly removed methods may be redeclared in the extension.
    Internal transitions are lexical and do not escape the base. -/
private def inheritUnit (name : String) (base : Declarations) (words : List String)
    (ts : Tokens) : Except String (Declarations × List String × Tokens) := do
  let "extends" :: fromName :: rest := ts | throw "unused base declaration"
  let c := base.spec
  unless fromName == c.name && name != c.name do throw "wrong base declaration"
  if base.constructorSeen || base.linked || c.transient then throw "base contract must be standalone"
  let (omitNames,rest) ← match rest with
    | "except" :: more => arguments methodName more
    | _ => pure ([],rest)
  unless decide omitNames.Nodup && omitNames.all (fun n => (c.method n).isSome) do
    throw "unknown or repeated method in except"
  let methods := c.methods.filter fun m => !omitNames.contains m.name
  return ({base with spec := {c with name,methods}}, words.filter (!omitNames.contains ·), rest)

/-- No identifier can contain $. The frame belongs to method scope and
    cannot occur in a constructor, a constant or a persistent invariant. -/
private def withAmbient (d : Declarations) : Declarations :=
  let nums := ["$balance","$timestamp","$value"]
  let spec := {d.spec with
    addresses := d.spec.addresses ++ ["$self"],
    scalars := d.spec.scalars ++ nums}
  let env := ("$self",Value.mk .address (.scalar "$self") false) ::
    (nums.map (fun n => (n,Value.mk .nat (.scalar n) false))) ++ d.env
  {d with env,spec}

private def unit (raw : List Nat) (imports : Imports)
    (base : Option (Declarations × List String)) : Except String (Declarations × List String × List Transition) := runParser do
  unless raw.length ≤ 16384 do throw "contract exceeds 16384 bytes"
  unless decide (imports.links.map Prod.fst).Nodup &&
      decide (imports.interfaces.map Prod.fst).Nodup do throw "duplicate imports"
  let "contract" :: name :: ts ← tokenize raw | throw "expected contract name"
  fresh {} [] name
  let (start,retained,ts) ← match base with
    | some (d,ws) => inheritUnit name d ws ts
    | none => pure ({spec := {name,methods := []}},[],ts)
  let (api,"{" :: ts) ← (match ts with
    | "implements" :: api :: more => do pure (some (← imports.lookup api),more)
    | _ => pure (none,ts)) | throw "expected a contract body"
  let (transient,ts) := match ts with
    | "guard" :: "transient" :: more => (true,more)
    | _ => (false,ts)
  let spec := {start.spec with
    transient,
    events := start.spec.events ++ (api.map Interface.events).getD [],
    errors := start.spec.errors ++ (api.map Interface.errors).getD []}
  if imports.ambient && !(start.checked.getD []).isEmpty then
    throw "uint256 state is unsupported in service extensions"
  let checked := if imports.ambient then none else some (start.checked.getD [])
  let (d,ts) ← declarationsP imports 256 {start with spec,checked} ts
  unless imports.links.isEmpty || d.linked do throw "unexpected link addresses"
  let d := if imports.ambient then withAmbient d else d
  let (methods,defs) ← methodTableP d.types transient d.env 256 [] ts
  -- Inherited methods already carry their checks, only process new entries.
  let methods ← Storage.methods (d.checked.getD []) methods
  let c := {d.spec with methods := d.spec.methods ++ methods.map Prod.fst}
  let words := retained ++ (methods.filter Prod.snd).map (·.1.name)
  match api with
  | some target =>
    unless words.isEmpty && c.implementsABI target do throw "contract does not implement the ABI"
  | none => unless c.valid do throw "invalid contract, invariants or ABI"
  return ({d with spec := c},words,defs)

/-- A continuation of the same unit may explicitly reuse lexical transitions.
    A derived contract still sees only the declarations of its base. -/
def elaborate (raw : List Nat) (imports : Imports := {}) :
    Except String (Declarations × List String × List Transition) := do
  let base ← imports.base.mapM fun src => do
    let (d,words,_) ← unit src {} none
    return (d,words)
  unit raw imports base

/-- One closed base may be supplied as bytes, never as executable code
    or an unchecked symbol table. Both files are part of Translation. -/
def parse (raw : List Nat) (imports : Imports := {}) : Except String Program := do
  let (d,words,_) ← elaborate raw imports
  return ⟨d.spec,words⟩

structure Translation (raw : List Nat) (p : Program) (imports : Imports := {}) : Prop where
  decoded : (parse raw imports).toOption = some p

theorem Translation.unique {raw : List Nat} {a b : Program} {i : Imports}
    (ha : Translation raw a i) (hb : Translation raw b i) : a = b :=
  Option.some.inj (ha.decoded.symm.trans hb.decoded)

end FormalEVM.DSL.Source
