/-!
From text to a surface tree. This file knows the grammar and nothing about
names or types. Line breaks and indentation have no meaning. A comment starts
with `//` and ends with the line. It cannot hold characters that may show it
differently, for example with its end on a line of its own.
-/
namespace Hence.Core.Spec.Surface

inductive Term where
  | num (n : Nat)
  /-- `0x` and this many hexadecimal digits, but not forty. With 64 it is a `bytes32`. -/
  | hex (digits n : Nat)
  /-- `0x` and forty hexadecimal digits. -/
  | address (n : Nat)
  | text (s : String)
  | name (x : String)
  | field (t : Term) (x : String)
  | at (t i : Term)
  | app (f : String) (args : List Term)
  /-- `t.f(args)`, only after `call`. -/
  | invoke (t : Term) (f : String) (args : List Term)
  | bin (op : String) (x y : Term)
  | not (x : Term)
  | ite (c x y : Term)
  /-- `each`, `sum` or `product` over a finite enumeration. -/
  | over (how x set : String) (body : Term)
  | vector (xs : List Term)
  | tuple (xs : List Term)
  deriving Repr, Inhabited

/-- `UInt`, `String[64]`, `UInt[Coin]`. -/
structure Type' where
  name : String
  size : Option String := none
  deriving Repr, Inhabited

structure Param where
  name : String := ""
  type : Option Type' := none
  deriving Repr, Inhabited

/-- What stands behind `else`: a text, an error with its values, `invalid` or `its reason`. -/
structure Why where
  text : Option String := none
  invalid : Bool := false
  its : Bool := false
  name : String := ""
  args : List Term := []
  deriving Repr, Inhabited

/-- A right-hand side with an effect or an unknown. -/
inductive Source where
  | term (t : Term)
  | choose (how : String) (test : Option Term)
  | call (t : Term) (value : Option Term) (during : Option (List String)) (why : Option Why)
  | create (contract : String) (args : List Term) (value : Option Term) (why : Option Why)
  deriving Repr, Inhabited

inductive Stmt where
  | bind (line : Nat) (names : List String) (type : Option Type') (rhs : Source)
  /-- `let xs = each i in S { …  return e }` -/
  | gather (line : Nat) (x : String) (type : Option Type') (i set : String) (body : List Stmt)
  | require (line : Nat) (test : Source) (why : Option Why)
  | assign (line : Nat) (place : Term) (op : String) (rhs : Source)
  | emit (line : Nat) (event : String) (args : List Term)
  /-- `send(to, amount)`, and `send(to, amount) with 2300 gas` for code that names the gas. -/
  | send (line : Nat) (to amount : Term) (gas : Option Nat) (during : Option (List String)) (why : Option Why)
  /-- A call or a transition used for its effect only. -/
  | perform (line : Nat) (what : Source)
  | branch (line : Nat) (test : Term) (yes no : List Stmt)
  | each (line : Nat) (i set : String) (body : List Stmt)
  | ret (line : Nat) (rhs : Source)
  deriving Repr, Inhabited

structure Head where
  name : String
  params : List Param := []
  outputs : Option (List Type') := none
  view : Bool := false
  payable : Bool := false
  deriving Repr, Inhabited

structure Peer where
  interface : String
  trust : Option (String × String) := none
  deriving Repr, Inhabited

/-- A line of the `abi` section: the external signature of a method or an event.
    `I.m` is a method of the interface `I`, and `constructor` is a method too. -/
structure External where
  line : Nat
  event : Bool
  name : String
  /-- The name in the ABI, if it is another one. -/
  said : Option String := none
  /-- Every ABI type, and whether an event indexes the value. -/
  inputs : List (Bool × String)
  outputs : Option (List String)
  /-- `= upgrade`: the method that replaces the code. -/
  upgrade : Bool := false
  deriving Repr, Inhabited

inductive Law where
  | holds (test : Term)
  /-- Names with their types: `each p: Pool, a: address, …`. -/
  | every (names : List (String × String)) (test : Term)
  | grows (num den : Term)
  deriving Repr, Inhabited

inductive Decl where
  | const (x : String) (set : Option String) (value : Term)
  | enum (name : String) (members : List String)
  | interface (name : String) (methods : List Head)
  /-- Conditions on single answers of the methods of an interface. -/
  | assumption (name interface : String) (laws : List Term)
  | endpoint (name : String) (peer : Peer)
  | entity (name : String) (key : Param) (fields : List Param)
  | relation (name : String) (keys : List Type') (value : Option Type') (fields : List Param)
  | state (names : List String) (type : Type')
  | invariant (law : Law)
  | curve (name : String) (params : List Param) (level : String) (lets : List (String × Term)) (equation : Term)
  | function (name : String) (params : List Param) (value : Term)
  | event (name : String) (inputs : List Param)
  /-- Signatures, and the values that everybody can read under a name. -/
  | abi (lines : List External) (views : List (Nat × String × Term))
  | error (name : String) (inputs : List Param)
  /-- How the code of others reads calldata and answers, see `Spec.Decoding`. -/
  | decodes (short created wide answers : Bool)
  /-- The address that may replace the code. -/
  | upgradeable (who : Term)
  /-- The old version, the views that may change, and the lines `field = value`. -/
  | upgrade (old : String) (except : List String) (lines : List (Nat × Term × Term))
  | creation (head : Head) (body : List Stmt)
  | transition (name : String) (params : List Param) (body : List Stmt)
  | method (head : Head) (domain : Option Term) (body : List Stmt)
  /-- With `any` also for calls that name no method. -/
  | receive (any : Bool) (body : List Stmt)
  deriving Repr, Inhabited

structure Contract where
  line : Nat
  name : String
  base : Option String := none
  decls : List (Nat × Decl)
  /-- Interfaces and assumptions declared outside of all contracts. -/
  shared : List (Nat × Decl) := []
  deriving Repr, Inhabited

/- ## Words -/

inductive Token where
  | word (s : String)
  | text (s : String)
  | mark (s : String)
  deriving Repr, DecidableEq, Inhabited

structure Lexeme where
  token : Token
  line : Nat
  deriving Repr, Inhabited

private def wordChar (c : Char) : Bool := c.isAlphanum || c == '_'

private def marks : List (List Char) :=
  ["==","!=",">=","<=","+=","-=","&&","||"].map String.toList

/-- Characters that a viewer may show as a line break, or that reorder the text around them:
    controls except the tab, separators of lines and paragraphs, and marks of direction. -/
private def misleading (c : Char) : Bool :=
  let n := c.toNat
  n < 32 && n != 9 || 127 ≤ n && n < 160 || n == 0x61c || n == 0x200e || n == 0x200f ||
    0x2028 ≤ n && n ≤ 0x202e || 0x2066 ≤ n && n ≤ 0x2069

private inductive Mode where
  | code | string | comment
  /-- The second character of a mark that was already produced. -/
  | second

/-- `word` holds the characters read so far, last one first. -/
private def scan (line : Nat) (word : List Char) (mode : Mode) :
    List Char → List Lexeme → Except String (List Lexeme)
  | [], out => match mode with
    | .string => throw s!"line {line}: the closing quote of a text is missing"
    | _ => pure (flush out).reverse
  | c :: cs, out => match mode with
    | .second => scan line [] .code cs out
    | .comment =>
      if c == '\n' then scan (line+1) [] .code cs out
      else if misleading c && !(c == '\r' && cs.head? == some '\n') then
        throw s!"line {line}: a comment contains the character {c.toNat}, which can hide where it ends"
      else scan line [] .comment cs out
    | .string =>
      if c == '"' then scan line [] .code cs (⟨.text (String.ofList word.reverse),line⟩ :: out)
      else if c == '\n' then throw s!"line {line}: the closing quote of a text is missing"
      else if c.toNat < 32 || c.toNat > 126 then throw s!"line {line}: expected printable ASCII"
      else scan line (c :: word) .string cs out
    | .code =>
      if wordChar c then scan line (c :: word) .code cs out else
      let out := flush out
      if c == '\n' then scan (line+1) [] .code cs out
      else if c.isWhitespace then scan line [] .code cs out
      else if c == '"' then scan line [] .string cs out
      else if c.toNat == 0xfeff then throw s!"line {line}: the file begins with a byte order mark. Save it as UTF-8 without one"
      else if c == '/' && cs.head? == some '/' then scan line [] .comment cs out
      else
        let two := c :: cs.head?.toList
        if marks.contains two then scan line [] .second cs (⟨.mark (String.ofList two),line⟩ :: out)
        else scan line [] .code cs (⟨.mark (String.singleton c),line⟩ :: out)
where
  flush (out : List Lexeme) : List Lexeme :=
    if word.isEmpty then out else ⟨.word (String.ofList word.reverse),line⟩ :: out

def tokens (source : String) : Except String (List Lexeme) := scan 1 [] .code source.toList []

/- ## Grammar -/

abbrev P := StateT (List Lexeme) (Except String)

def here : P Nat := do return (← get).head?.elim 0 (·.line)

/-- What an author means who writes these words out of habit from another language. -/
def habit : List Token → Option String
  | .mark "/" :: .mark "*" :: _ => some "a comment begins with // and ends with its line"
  | .mark ";" :: _ => some "nothing stands at the end of a line, so leave out the ;"
  | .word "returns" :: _ => some "the type of a result stands behind a colon, as in f(n: UInt): UInt"
  | .mark "," :: .text _ :: _ => some "the reason stands behind else, as in require n > 0 else \"too small\""
  | .mark "+" :: .mark "+" :: _ | .mark "-" :: .mark "-" :: _ => some "a field changes with +=, -= or =, as in x += 1"
  | .mark o :: .mark "=" :: _ => if ["*","/","%"].contains o then some s!"a field changes with +=, -= or =, as in x = x {o} 2" else none
  | _ => none

def error {α} (message : String) : P α := do
  let rest ← get
  let message := (habit ((rest.take 2).map (·.token))).getD message
  match rest with
  | t :: _ => throw s!"line {t.line}: {message}"
  | [] => throw s!"end of file: {message}"

def ahead (n : Nat := 0) : P (Option Token) := do return ((← get)[n]?).map (·.token)
def skip : P Unit := modify (·.drop 1)

/-- The next token is this word or mark. A string never matches. -/
def sees (s : String) (n : Nat := 0) : P Bool := do
  return match ← ahead n with
    | some (.word x) | some (.mark x) => x == s
    | _ => false

def accept (s : String) : P Bool := do
  if ← sees s then skip; return true
  return false

def expect (s : String) : P Unit := do
  unless ← accept s do error s!"expected {s}"

def reserved : List String :=
  ["let","require","if","then","else","return","emit","send","call","create","each","in","where",
   "external","view","payable","constructor","transition","function","curve","state","entity",
   "relation","endpoint","interface","enum","const","event","error","invariant","receive","contract","abi",
   "during","except","indexed","true","false","zero","self","caller","now","paid"]

def ident : P String := do
  match ← ahead with
  | some (.word x) =>
    if (x.toList.head?.any Char.isDigit) || reserved.contains x then error s!"expected a name, found {x}"
    skip
    return x
  | _ => error "expected a name"

/-- A name of the ABI. It can be a word that the language needs itself, such as `state`. Only `constructor` is no method in
    any language. -/
def outside : P String := do
  match ← ahead with
  | some (.word x) =>
    if x.toList.head?.any Char.isDigit || x == "constructor" then error s!"expected a name, found {x}"
    skip
    return x
  | _ => error "expected a name"

private def digits (base : Nat) (cs : List Char) : Option Nat :=
  if cs.isEmpty then none else
  cs.foldlM (init := 0) fun n c => do
    let d ← if c.isDigit then some (c.toNat - 48)
      else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 87)
      else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 55) else none
    if d < base then some (base*n + d) else none

def number (s : String) : Option Nat :=
  match s.toList with
  | '0' :: 'x' :: cs => digits 16 cs
  | cs => digits 10 cs

def numeral : P String := do
  match ← ahead with
  | some (.word x) =>
    unless (number x).isSome do error s!"bad number {x}"
    skip
    return x
  | _ => error "expected a number"

/-- Items separated by commas up to the closing mark, which is consumed. -/
def separated {α} (close : String) (item : P α) : Nat → P (List α)
  | 0 => error "list is too long"
  | n+1 => do
    if ← accept close then return []
    let x ← item
    if ← accept close then return [x]
    expect ","
    return x :: (← separated close item n)

def items {α} (close : String) (item : P α) : P (List α) := separated close item 256

def names : P (List String) := do expect "("; items ")" ident

/-- Binding strength of the binary operators. -/
def strength : String → Option Nat
  | "||" => some 1
  | "&&" => some 2
  | "==" | "!=" | "<" | "<=" | ">" | ">=" => some 3
  | "+" | "-" => some 4
  | "*" | "/" | "%" => some 5
  | "^" => some 6
  | _ => none

/-- The search `max ? { … }` is a statement's right side and no operand. -/
private def unnamed : String :=
  "a search with ? cannot stand inside of an expression. It is a statement of its own in the body of a method or transition, such as let x = max ? { … }, and the expression then uses x"

/-- No condition goes on with =, although it is easy to write one. -/
def compared : P Unit := do
  if ← sees "=" then error "a condition compares two values with =="

def tooLong : String := "this expression is too long, or its parts are nested too deeply"
def tooMany : String := "there are too many statements here, or they are nested too deeply"

mutual
/-- An expression whose operators bind at least as strongly as `level`. -/
def term (level : Nat) : Nat → P Term
  | 0 => error tooLong
  | n+1 => do
    if ← accept "if" then
      let c ← term 1 n
      compared
      expect "then"
      let x ← term 1 n
      expect "else"
      return .ite c x (← term 1 n)
    -- A negation is an operand like any other, so an operator may follow it.
    let x ← if ← accept "!" then .not <$> term 7 n else operand n
    operators level x n

def operand : Nat → P Term
  | 0 => error tooLong
  | n+1 => do
    let x ← suffixes (← atom n) n
    if ← sees "." then error "write `call` before an external call"
    return x

def operators (level : Nat) (x : Term) : Nat → P Term
  | 0 => error tooLong
  | n+1 => do
    let some (.mark op) ← ahead | return x
    let some s := strength op | return x
    if s < level then return x
    skip
    -- Powers associate to the right, the others to the left. Comparisons do not chain.
    let y ← term (if op == "^" then s else s+1) n
    let xy := Term.bin op x y
    if s == 3 then operators' level xy n else operators level xy n

/-- After a comparison only weaker operators may follow. -/
def operators' (level : Nat) (x : Term) : Nat → P Term
  | 0 => error tooLong
  | n+1 => do
    if let some (.mark op) ← ahead then
      if strength op == some 3 then error "comparisons cannot be chained. Write a < b && b < c for a < b < c"
    operators level x n

def atom : Nat → P Term
  | 0 => error tooLong
  | n+1 => do
    match ← ahead with
    | some (.text s) => skip; return .text s
    | some (.mark "(") =>
      skip
      match ← items ")" (term 1 n) with
      | [] => error "expected an expression"
      | [x] => return x
      | xs => return .tuple xs
    | some (.mark "[") =>
      skip
      let xs ← items "]" (term 1 n)
      if xs.isEmpty then error "empty list"
      return .vector xs
    | some (.word x) =>
      if x.toList.head?.any Char.isDigit then
        let k := (number (← numeral)).getD 0
        return if !x.startsWith "0x" then .num k else if x.length == 42 then .address k else .hex (x.length - 2) k
      if ["min","max"].contains x && (← sees "?" 1) then error unnamed
      let over ← sees "in" 2
      if ["each","sum","product"].contains x && over then
        skip
        let i ← ident
        expect "in"
        let set ← ident
        expect "{"
        let body ← term 1 n
        expect "}"
        return .over x i set body
      if ["true","false","zero","self","caller","now","paid"].contains x then skip; return .name x
      named n
    | some (.mark "?") => error unnamed
    | _ => error "expected an expression"

/-- `x` or `x(args)`. -/
def named : Nat → P Term
  | 0 => error tooLong
  | n+1 => do
    let x ← ident
    if ← accept "(" then return .app x (← items ")" (term 1 n))
    return .name x

/-- Indices and fields. A call `x.f(…)` begins behind them. -/
def suffixes (x : Term) : Nat → P Term
  | 0 => error tooLong
  | n+1 => do
    if ← accept "[" then
      let i ← term 1 n
      expect "]"
      return ← suffixes (.at x i) n
    if (← sees ".") && !(← sees "(" 2) then
      if let (.num _,some (.word y)) := (x,← ahead 1) then
        if y.toList.head?.any Char.isDigit then
          error "there are no fractions. Write 3 / 2 for 1.5, which rounds down, or count in smaller units"
      skip
      return ← suffixes (.field x (← ident)) n
    return x
end

def depth : Nat := 512
def expression : P Term := term 1 depth
def condition : P Term := do
  let t ← expression
  compared
  return t
/-- Something that can be changed or asked: a field, a record or a local name. -/
def place : P Term := do suffixes (← named depth) depth
def arguments : P (List Term) := do expect "("; items ")" expression

def type' : P Type' := do
  let name ← ident
  let size ← if ← accept "[" then
      if ← sees "]" then error s!"a list has a fixed length, such as {name}[3]"
      let n ← if let some (.word x) ← ahead then
          if x.toList.head?.any Char.isDigit then numeral else ident
        else ident
      expect "]"
      if ← sees "[" then error "a type has one pair of brackets, so there are no lists of lists and no lists of texts"
      pure (some n)
    else pure none
  return ⟨name,size⟩

/-- `x: T`, or only `x` if that is `enough`. -/
private def param (enough : Bool) : P Param := do
  let name ← ident
  if ← accept ":" then return {name, type := some (← type')}
  unless enough do error s!"the parameter {name} needs a type, such as {name}: UInt"
  return {name}

/-- `T` or `x: T`, for what others receive. -/
private def input : P Param := do
  let name ← if ← sees ":" 1 then do let x ← ident; expect ":"; pure x else pure ""
  if ← sees "indexed" then error "the abi section says which values an event indexes, such as event Paid(indexed address, uint256)"
  return {name, type := some (← type')}

def params : P (List Param) := do expect "("; items ")" (param false)
/-- The parameters of a `function` or a `curve`. -/
def variables : P (List Param) := do expect "("; items ")" (param true)
def inputs : P (List Param) := do expect "("; items ")" input

/- ### Statements -/

/-- A word that is also free as a name. It is one if an index, a field or a change follows. -/
private def acceptWord (word : String) : P Bool := do
  if (← sees word) && !(← ["[",".","=","+=","-="].anyM (sees · 1)) then
    skip
    return true
  return false

/-- These words can follow what is a complete statement without them. No transition has such a name, because
    `value(x)` would be both the end of a call and a statement of its own. -/
private def continuing : List String := ["value","from","to","of","with"]
private def transitionName (x : String) : P Unit := do
  if continuing.contains x then error s!"{x} cannot name a transition, it belongs to calls and payments"

private def choice : P (Option String) := do
  if ← accept "?" then return some "only"
  for how in ["min","max"] do
    if (← sees how) && (← sees "?" 1) then
      skip; skip
      return some how
  return none

/-- `= ?`, `= min ?` or `= max ?`, with a condition in braces. -/
private def unknown : P (Option Source) := do
  let some how ← choice | return none
  unless ← accept "{" do return some (.choose how none)
  let test ← condition
  expect "}"
  return some (.choose how (some test))

/-- `its reason` stands only behind a call, since nobody else can have said something. -/
private def why (called : Bool := false) : P (Option Why) := do
  unless ← accept "else" do return none
  if let some (.text s) ← ahead then
    skip
    return some {text := some s}
  if (← sees "its") && (← sees "reason" 1) then
    unless called do
      error "`its reason` stands only behind a call. Write `let ok = call …(…) else its reason`, then `require ok`"
    skip; skip
    return some {its := true}
  let name ← ident
  -- `invalid` without parentheses: the code ends with INVALID. `sees` only looks, so it may stand in the condition.
  if name == "invalid" && !(← sees "(") then return some {invalid := true}
  return some {name, args := ← arguments}

/-- The methods that stay open meanwhile, `none` if all do. -/
private def open_ : P (Option (List String)) := do
  unless ← accept "during" do return some []
  if ← acceptWord "any" then return none
  expect "("
  items ")" do if ← accept "receive" then return "receive" else ident

/-- Without `own` an `else` behind a call belongs to the statement around it. -/
def source (own : Bool := true) : P Source := do
  let reason := if own then why true else pure none
  if ← accept "call" then
    let target ← place
    unless ← accept "." do error "expected call peer.method(…)"
    let t := .invoke target (← ident) (← arguments)
    let value ← if ← acceptWord "value" then some <$> expression else pure none
    return .call t value (← open_) (← reason)
  if ← accept "create" then
    let name ← ident
    let args ← arguments
    let value ← if ← acceptWord "value" then some <$> expression else pure none
    return .create name args value (← reason)
  return .term (← expression)

/-- Try `first`. If it fails, start again with `second`. -/
private def orElse {α} (first second : P α) : P α := fun ts =>
  match first ts with
  | .ok r => .ok r
  | .error _ => second ts

/-- `receive n of token from x` and `pay n of token to x` stand for the ERC-20 transfer and the
    demand that it succeeds. Without `x` it is the caller. An `else` covers both
    ways to fail. -/
private def payment (line : Nat) (incoming : Bool) : P Stmt := do
  let amount ← expression
  unless ← acceptWord "of" do error "expected of"
  let token ← place
  let other ← if ← acceptWord (if incoming then "from" else "to") then expression
    else pure (.name "caller")
  let during ← open_
  let why ← why true
  -- An answer `false` says nothing more.
  let no := why.filter (!·.its)
  return .require line (.call (if incoming then .invoke token "transferFrom" [other,.name "self",amount]
    else .invoke token "transfer" [other,amount]) none during why) no

mutual
def statement : Nat → P Stmt
  | 0 => error tooMany
  | n+1 => do
    let line ← here
    if ← accept "let" then
      unless ← sees "(" do return ← binding line (← ident) n
      let xs ← names
      expect "="
      return .bind line xs none (← source)
    if ← accept "require" then
      let test ← if ← sees "call" then source false else .term <$> condition
      return .require line test (← why)
    if ← accept "emit" then return .emit line (← ident) (← arguments)
    if ← accept "send" then
      expect "("
      let to ← expression
      expect ","
      let amount ← expression
      expect ")"
      let gas ← if ← acceptWord "with" then do
          let n := (number (← numeral)).getD 0
          unless ← acceptWord "gas" do error "expected gas"
          pure (some n)
        else pure none
      return .send line to amount gas (← open_) (← why true)
    if ← accept "if" then
      let test ← condition
      expect "{"
      let yes ← block n
      let no ← if ← accept "else" then
          if ← sees "if" then List.singleton <$> statement n
          else do expect "{"; block n
        else pure []
      return .branch line test yes no
    if ← accept "each" then
      let i ← ident
      expect "in"
      let set ← ident
      expect "{"
      return .each line i set (← block n)
    if ← sees "invariant" then
      error "an invariant is a promise of the contract and stands outside of its methods. The condition of a chosen value stands behind the choice, such as x = max ? { x * x <= n }"
    if ← accept "receive" then return ← payment line true
    let change : P Stmt := do
      let place ← place
      if ← accept "=" then
        if let some s ← unknown then return .assign line place "=" s
        return .assign line place "=" (← source)
      for op in ["+=","-="] do
        if ← accept op then return .assign line place op (← source)
      let .app f _ := place | match place, habit ((← get).map (·.token)) with
        | .name "for", _ | .name "while", _ => throw s!"line {line}: the language has no loop with a counter. A line for every member of a set begins with each"
        | _, some said => throw s!"line {line}: {said}"
        | _, _ => throw s!"line {line}: this statement has no effect"
      transitionName f
      return .perform line (.term place)
    -- `pay (a + b) of token` is a payment, `pay(x)` without `of` a transition.
    if (← sees "pay") && (← sees "(" 1) then return ← orElse (do skip; payment line false) change
    if ← acceptWord "pay" then return ← payment line false
    if ← accept "return" then return .ret line (← source)
    if (← sees "call") || (← sees "create") then return .perform line (← source)
    change

/-- After `let x`. -/
def binding (line : Nat) (x : String) : Nat → P Stmt
  | 0 => error tooMany
  | n+1 => do
    let type ← if ← accept ":" then some <$> type' else pure none
    expect "="
    if let some s ← unknown then
      if s matches .choose _ none then error "`?` needs a name and a condition"
      if type.isSome then error "a chosen number needs no type"
      return .bind line [x] none s
    let direct : P Stmt := do return .bind line [x] type (← source)
    unless ← sees "each" do return ← direct
    orElse direct do
      expect "each"
      let i ← ident
      expect "in"
      let set ← ident
      expect "{"
      return .gather line x type i set (← block n)

/-- Statements up to the closing brace. -/
def block : Nat → P (List Stmt)
  | 0 => error tooMany
  | n+1 => do
    if ← accept "}" then return []
    let s ← statement n
    return s :: (← block n)
end

def body : P (List Stmt) := do expect "{"; block depth

/- ### Declarations -/

private def peer : P Peer := do
  let interface ← ident
  for how in ["assumed","certified"] do
    if ← accept how then return ⟨interface,some (how,← ident)⟩
  return ⟨interface,none⟩

private def outputs : P (Option (List Type')) := do
  unless ← accept ":" do return none
  if ← accept "(" then return some (← items ")" type')
  return some [← type']

private def head (params : P (List Param)) : P Head := do
  let view ← accept "view"
  let payable ← accept "payable"
  return {name := ← ident, params := ← params, outputs := ← outputs, view, payable}

/-- `uint256`, `uint256[3]`, `(uint256,uint256)` or `bool?`. -/
private def abiType : P String := do
  if ← accept "(" then
    let a ← ident; expect ","; let b ← ident; expect ")"
    return s!"({a},{b})"
  let name ← ident
  let size ← if ← accept "[" then do let n ← numeral; expect "]"; pure s!"[{n}]" else pure ""
  return name ++ size ++ (if ← accept "?" then "?" else "")

/-- `x = value`, or `x` for `x = x`. -/
private def shown (line : Nat) : P (Nat × String × Term) := do
  let x ← if ← sees "=" 1 then outside else ident
  return (line,x,← if ← accept "=" then expression else pure (.name x))

private def shownRow (line : Nat) : Nat → P (List (Nat × String × Term))
  | 0 => error "too many names"
  | n+1 => do
    let x ← shown line
    if ← accept "," then return x :: (← shownRow line n)
    return [x]

private def external : P External := do
  let line ← here
  let event ← accept "event"
  let (name,said) ← if event then pure (← ident,none) else if ← accept "constructor" then pure ("constructor",none) else do
    let name ← ident
    let name ← if ← accept "." then (fun m => s!"{name}.{m}") <$> ident else pure name
    pure (name,← if ← accept "as" then some <$> outside else pure none)
  expect "("
  let inputs ← items ")" do return (← accept "indexed",← abiType)
  let outputs ← if ← accept ":" then
      if ← accept "(" then some <$> items ")" abiType else some <$> List.singleton <$> abiType
    else pure none
  let upgrade ← accept "="
  if upgrade then
    expect "upgrade"
    if event || name == "constructor" || name.contains '.' then error "the method that upgrades has a name of its own, as in install(address) = upgrade"
    if let some x := said then
      error s!"the method that upgrades has no name in the source, so write {x}(address) = upgrade"
  return {line, event, name, said, inputs, outputs, upgrade}

/-- `item` repeated up to the closing brace. -/
private def many {α} (item : P α) : Nat → P (List α)
  | 0 => error "too many declarations"
  | n+1 => do
    if ← accept "}" then return []
    let x ← item
    return x :: (← many item n)

private def braces {α} (item : P α) : P (List α) := do expect "{"; many item 1024

/-- `a: A, b: B,` in front of a condition. -/
private def typed : Nat → P (List (String × String))
  | 0 => error "too many names"
  | n+1 => do
    unless ← sees ":" 1 do return []
    let x ← ident
    skip
    let t ← ident
    expect ","
    return (x,t) :: (← typed n)

def law : P Law := do
  if (← sees "each") && (← sees ":" 2) then
    skip
    let names ← typed 16
    if (← sees "each") && (← sees ":" 2) then error "one each covers all names, as in each a: A, b: B, …"
    return .every names (← condition)
  match ← expression with
  | .app "nondecreasing" [.bin "/" a b] => return .grows a b
  | .app "nondecreasing" [t] => return .grows t (.num 1)
  | t =>
    compared
    return .holds t

private def bindings : Nat → P (List (String × Term))
  | 0 => error "too many bindings"
  | n+1 => do
    unless ← accept "let" do return []
    let x ← ident
    expect "="
    let t ← expression
    return (x,t) :: (← bindings n)

/-- `x, y: T` -/
private def fields : P (List String × Type') := do
  let rec more : Nat → P (List String)
    | 0 => error "too many names"
    | n+1 => do
      let x ← ident
      if ← accept "," then return x :: (← more n)
      return [x]
  let xs ← more 64
  expect ":"
  let t ← type'
  if ← sees "," then error "no comma stands behind the type of a field. It only joins names of the same type, as in a, b: UInt"
  return (xs,t)

private def fieldRow : P (List Param) := do
  let (xs,t) ← fields
  return xs.map fun name => {name, type := some t}

def declaration : P Decl := do
  let some (.word word) ← ahead | error "expected a declaration"
  skip
  match word with
  | "const" =>
    let x ← ident
    let set ← if ← accept "[" then do let s ← ident; expect "]"; pure (some s) else pure none
    expect "="
    return .const x set (← expression)
  | "enum" =>
    let name ← ident
    expect "{"
    return .enum name (← items "}" ident)
  | "interface" =>
    let name ← ident
    return .interface name (← braces do let _ ← accept "external"; head inputs)
  | "assumption" =>
    let name ← ident
    expect "of"
    return .assumption name (← ident) (← braces expression)
  | "endpoint" =>
    let name ← ident
    expect "using"
    return .endpoint name (← peer)
  | "entity" =>
    let name ← ident
    expect "("
    let x ← ident
    unless ← accept ":" do error "the key of an entity needs a type"
    let key : Param := {name := x, type := some (← type')}
    unless ← accept ")" do error s!"an entity has one key. A relation has several, such as relation {name}(address, UInt) \{ … }"
    if ← sees "using" then
      error s!"an entity has no interface. Declare an endpoint, such as endpoint Source using …, and call Source(x) for a record x of {name}"
    return .entity name key (← braces fieldRow).flatten
  | "relation" =>
    let name ← ident
    expect "("
    let keys ← items ")" type'
    if keys.isEmpty then error s!"a relation has a key. Without one it is a field, such as state {name}: UInt"
    if ← sees "{" then return .relation name keys none (← braces fieldRow).flatten
    expect ":"
    return .relation name keys (some (← type')) []
  | "state" =>
    let (xs,t) ← fields
    return .state xs t
  | "invariant" => return .invariant (← law)
  | "curve" =>
    let name ← ident
    let ps ← variables
    expect "="
    let level ← ident
    expect "{"
    let lets ← bindings 64
    let equation ← expression
    expect "}"
    return .curve name ps level lets equation
  | "function" =>
    let name ← ident
    let ps ← variables
    if ← sees "{" then error "a function is one formula behind =. A transition holds statements"
    expect "="
    return .function name ps (← expression)
  | "event" => return .event (← ident) (← inputs)
  | "error" => return .error (← ident) (← inputs)
  | "abi" =>
    let rows ← braces do
      let line ← here
      if ← accept "view" then return (none,← shownRow line 64) else return (some (← external),[])
    return .abi (rows.filterMap (·.1)) (rows.flatMap (·.2))
  | "decodes" =>
    -- `short` means calls and the constructor, `short constructor` only the constructor.
    -- `wide` means arguments and answers, `wide answers` only the answers.
    let mut short := false
    let mut created := false
    let mut wide := false
    let mut answers := false
    repeat
      if ← acceptWord "short" then
        if created then error "short twice"
        -- `constructor (` is the declaration in the next line.
        let only := (← sees "constructor") && !(← sees "(" 1)
        if only then skip
        created := true
        short := !only
      else if ← acceptWord "wide" then
        if answers then error "wide twice"
        wide := !(← acceptWord "answers")
        answers := true
      else break
    unless created || answers do error "expected short or wide"
    return .decodes short created wide answers
  | "upgradeable" =>
    expect "by"
    return .upgradeable (← expression)
  | "upgrade" =>
    expect "from"
    let old ← ident
    let except ← if ← accept "except" then names else pure []
    return .upgrade old except (← braces do
      let line ← here
      let field ← place
      expect "="
      return (line,field,← expression))
  | "constructor" =>
    let ps ← params
    let payable ← accept "payable"
    return .creation {name := "constructor", params := ps, payable} (← body)
  | "transition" =>
    let x ← ident
    transitionName x
    return .transition x (← params) (← body)
  | "external" =>
    let h ← head params
    let domain ← if ← accept "where" then some <$> expression else pure none
    let line ← here
    if ← accept "=" then return .method h domain [.ret line (← source)]
    return .method h domain (← body)
  | "receive" =>
    let any ← acceptWord "any"
    expect "("
    expect ")"
    return .receive any (← body)
  | "guard" => error "calls are closed to reentry by default, remove the guard declaration"
  | _ => error s!"unknown declaration {word}"

def contract : P Contract := do
  if ← sees "import" then error "imports come first"
  let line ← here
  expect "contract"
  let name ← ident
  let base ← if ← accept "extends" then some <$> ident else pure none
  if ← sees "except" then error "a contract takes over everything that it extends. Leave the method out of the other contract"
  return {line, name, base, decls := ← braces do return (← here, ← declaration)}

/-- Claims about a contract that should follow from its specification. -/
structure Property where
  line : Nat
  name : String
  contract : String
  /-- The last part names the methods that a claim leaves out. -/
  claims : List (Nat × Law × List String)
  deriving Repr, Inhabited

private def property : P Property := do
  let line ← here
  expect "property"
  let name ← ident
  expect "of"
  return {line, name, contract := ← ident, claims := ← braces do
    let line ← here
    let l ← law
    if ← accept "except" then
      unless l matches .grows .. do error "only nondecreasing has exceptions"
      return (line,l,← names)
    return (line,l,[])}

structure File where
  shared : List (Nat × Decl) := []
  contracts : List Contract := []
  properties : List Property := []

/-- A certificate of a contract says nothing about properties, so they cannot stand in its file. This finds one that does. -/
def File.misplaced (f : File) : Option String := do
  let x ← f.properties.head?
  guard !(f.contracts.isEmpty && f.shared.isEmpty)
  return s!"line {x.line}: a property needs a file of its own that imports {x.contract}. \
    Use hence prove for that file, and hence build and hence explain for the file of the contract"

private def topLevel : Nat → File → P File
  | 0, _ => error "too many contracts"
  | n+1, f => do
    if (← get).isEmpty then return f
    if (← sees "interface") || (← sees "assumption") then
      topLevel n {f with shared := f.shared ++ [(← here,← declaration)]}
    else if ← sees "property" then topLevel n {f with properties := f.properties ++ [← property]}
    else topLevel n {f with contracts := f.contracts ++ [← contract]}

/-- Interfaces outside of all contracts belong to each of them. -/
def read (source : String) : Except String File := do
  let last := (source.toList.filter (· == '\n')).length + 1
  match (topLevel 64 {}).run (← tokens source) with
  | .ok (f,_) => return {f with contracts := f.contracts.map ({· with shared := f.shared})}
  | .error e => throw (if e.startsWith "end of file" then s!"line {last}: {e}" else e)

/-- All contracts of a file. The last one is the subject, the others may be
    extended or created by it. -/
def parse (source : String) : Except String (List Contract) := do
  let f ← read source
  if let some e := f.misplaced then throw e
  return f.contracts

end Hence.Core.Spec.Surface
