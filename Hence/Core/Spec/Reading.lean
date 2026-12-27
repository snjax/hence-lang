import Hence.Core.Spec.Parse

/-!
How the parser read the conditions of a source, for the person who wrote them. Each condition that is
read with more parentheses than it has is printed with all of them, and so is each value that multiplies
a rounded quotient, and each `let` that names a condition. No proof and no certificate uses this file. A fault here can hide a surprising reading, but it cannot change what is proved.
-/
namespace Hence.Core.Spec.Surface

private def digitsOf (n : Nat) (digits : Nat := 40) : String :=
  let ds := String.ofList (Nat.toDigits 16 n)
  "0x" ++ String.ofList (List.replicate (digits - ds.length) '0') ++ ds

/-- The term with parentheses around every operand that is not a single thing. A power of two numbers counts
    as a number, and the order of `a + b + c`, `a * b * c`, `a && b && c` and `a || b || c` does not matter. -/
partial def Term.full : Term → String
  | .num n => toString n
  | .hex digits n => digitsOf n digits
  | .address n => digitsOf n
  | .text s => s!"\"{s}\""
  | .name x => x
  | .field t x => s!"{inner t}.{x}"
  | .at t i => s!"{inner t}[{i.full}]"
  | .app f xs => s!"{f}({row xs})"
  | .invoke t f xs => s!"{inner t}.{f}({row xs})"
  | .bin "^" (.num a) (.num b) => s!"{a}^{b}"
  | .bin "^" x y => s!"{inner x} ^ {inner y}"
  | .bin op x y => s!"{chained op x} {op} {operand y}"
  | .not x => s!"!{inner x}"
  -- Everything behind `else` belongs to it.
  | .ite c x y => s!"if {c.full} then {x.full} else {if y matches .ite .. then y.full else operand y}"
  | .over how x set t => s!"{how} {x} in {set} \{ {t.full} }"
  | .vector xs => s!"[{row xs}]"
  | .tuple xs => s!"({row xs})"
where
  operand (t : Term) : String := match t with
    | .bin "^" (.num _) (.num _) => t.full
    | _ => inner t
  inner (t : Term) : String := match t with
    | .bin .. | .ite .. | .not _ => s!"({t.full})"
    | _ => t.full
  chained (op : String) (t : Term) : String := match t with
    | .bin o .. => if o == op && ["+","*","&&","||"].contains op then t.full else operand t
    | _ => operand t
  row (xs : List Term) : String := String.intercalate ", " (xs.map Term.full)

def Law.full : Law → String
  | .holds t => t.full
  | .every names t => s!"each {String.join (names.map fun (x,type) => s!"{x}: {type}, ")}{t.full}"
  | .grows a (.num 1) => s!"nondecreasing({a.full})"
  | .grows a b => s!"nondecreasing({Term.full.operand a} / {Term.full.operand b})"

/-- Whether a quotient is rounded and then multiplied, as in `a / b * c` and `(a / b + 1) * c`. -/
partial def Term.magnifies : Term → Bool
  | .bin "*" x y => quotient x || quotient y || x.magnifies || y.magnifies
  | .bin _ x y | .at x y => x.magnifies || y.magnifies
  | .field t _ | .not t | .over _ _ _ t => t.magnifies
  | .ite c x y => c.magnifies || x.magnifies || y.magnifies
  | .app _ xs | .vector xs | .tuple xs => xs.any magnifies
  | .invoke t _ xs => (t :: xs).any magnifies
  | _ => false
where
  /-- A quotient in a factor, also in one of its summands or in a branch. -/
  quotient : Term → Bool
    | .bin "/" _ _ => true
    | .bin op x y => ["+","-","*"].contains op && (quotient x || quotient y)
    | .ite _ x y => quotient x || quotient y
    | _ => false

/-- A condition by its form. The type of a name isn't known here. -/
def Term.decides : Term → Bool
  | .bin op .. => ["==","!=","<","<=",">",">=","&&","||"].contains op
  | .not _ => true
  | .ite _ x y => x.decides || y.decides
  | _ => false

/-- How many words there are besides parentheses and commas, and for each pair of parentheses how many of
    them come before it and before its end. -/
def pairs (words : List Lexeme) : Nat × List (Nat × Nat) :=
  let (n,_,ps) := words.foldl (fun (n,open_,ps) w => match w.token with
    | .mark "(" => (n,n :: open_,ps)
    | .mark ")" => (n,open_.drop 1,(open_.headD 0,n) :: ps)
    | .mark "," => (n,open_,ps)
    | _ => (n+1,open_,ps)) (0,([] : List Nat),([] : List (Nat × Nat)))
  (n,ps)

/-- `text` is the reading of `words`. True if every pair of parentheses in it was written. If the words do
    not match, the reading is shown as well. -/
def asWritten (words : List Lexeme) (text : String) : Bool := match tokens text with
  | .error _ => false
  | .ok read =>
    let ((m,ps),(n,qs)) := (pairs words,pairs read)
    m == n && qs.all ps.contains

structure Reading where
  line : Nat
  text : String
  deriving Repr, BEq

/-- Runs the parser of a condition, and returns what is left behind it. `shape` puts the reading into the
    words around it. -/
private def one (line : Nat) (shape : String → String) (words : List Lexeme) (read : P String) : List Reading × List Lexeme :=
  match read.run words with
  | .error _ => ([],words)
  | .ok (text,rest) =>
    if asWritten (words.take (words.length - rest.length)) text then ([],rest) else ([⟨line,shape text⟩],rest)

/-- Conditions up to a closing brace. -/
private partial def several (shape : String → String) (read : P String) (words : List Lexeme) : List Reading × List Lexeme :=
  match words with
  | [] => ([],[])
  | w :: rest =>
    if w.token == .mark "}" then ([],rest) else
    let (out,left) := one w.line shape words read
    if left.length ≥ words.length then ([],words) else
    -- The methods that a claim leaves out.
    let left := if (left.head?.map (·.token)) == some (.word "except") then
      (left.dropWhile (·.token != .mark ")")).drop 1 else left
    let (more,left) := several shape read left
    (out ++ more,left)

/-- A value that multiplies a rounded quotient. In all others the conditions are still to be found. -/
private def value (line : Nat) (word : String) (words : List Lexeme) : List Reading × List Lexeme :=
  match expression.run words with
  | .ok (t,_) => if t.magnifies then one line (s!"{word} {·}") words (Term.full <$> expression) else ([],words)
  | .error _ => ([],words)

/-- A `let` that names a condition is always shown. The reasons to revert say only the name, and a mistake in the condition would be nowhere. -/
private def decided (line : Nat) (x : String) (words : List Lexeme) : List Reading × List Lexeme :=
  match expression.run words with
  | .ok (t,rest) => if t.decides then ([⟨line,s!"let {x} = {t.full}"⟩],rest) else ([],words)
  | .error _ => ([],words)

/-- The conditions behind each word that can only start one, the equation of a curve, and some values. -/
partial def Reading.scan (words : List Lexeme) : List Reading :=
  let term := Term.full <$> expression
  match words with
  | [] => []
  | ⟨.word "invariant",line⟩ :: rest => go (one line (s!"invariant {·}") rest (Law.full <$> law))
  | ⟨.word "where",line⟩ :: rest => go (one line (s!"where {·}") rest term)
  | ⟨.word "if",line⟩ :: rest => go (one line (s!"if {·}") rest term)
  | ⟨.word "require",line⟩ :: rest =>
    if starts rest then scan rest else go (one line (s!"require {·}") rest term)
  | ⟨.word how,line⟩ :: ⟨.mark "?",_⟩ :: ⟨.mark "{",_⟩ :: rest =>
    go (one line (s!"{if how == "min" || how == "max" then how ++ " " else ""}? \{ {·} }") rest term)
  | ⟨.mark "?",line⟩ :: ⟨.mark "{",_⟩ :: rest => go (one line (s!"? \{ {·} }") rest term)
  | ⟨.word "assumption",_⟩ :: ⟨.word name,_⟩ :: ⟨.word "of",_⟩ :: ⟨.word _,_⟩ :: ⟨.mark "{",_⟩ :: rest =>
    go (several (s!"assumption {name}: {·}") term rest)
  | ⟨.word "property",_⟩ :: ⟨.word name,_⟩ :: ⟨.word "of",_⟩ :: ⟨.word _,_⟩ :: ⟨.mark "{",_⟩ :: rest =>
    go (several (s!"property {name}: {·}") (Law.full <$> law) rest)
  | ⟨.word "curve",_⟩ :: ⟨.word name,_⟩ :: rest => match (do let _ ← params; expect "="; let _ ← ident; expect "{" : P Unit).run rest with
    | .ok (_,rest) => curve name rest
    | .error _ => scan rest
  | ⟨.word "let",line⟩ :: ⟨.word x,_⟩ :: ⟨.mark "=",_⟩ :: rest => match decided line x rest with
    | ([],_) => go (value line "=" rest)
    | found => go found
  | ⟨.word "return",line⟩ :: rest => go (value line "return" rest)
  | ⟨.mark m,line⟩ :: rest => if ["=","+=","-="].contains m then go (value line m rest) else scan rest
  | _ :: rest => scan rest
where
  go : List Reading × List Lexeme → List Reading := fun (out,rest) => out ++ scan rest
  /-- `require` can also stand before a call. -/
  starts : List Lexeme → Bool
    | ⟨.word x,_⟩ :: _ => x == "call" || x == "create"
    | ⟨.mark "?",_⟩ :: _ => true
    | _ => false
  curve (name : String) (words : List Lexeme) : List Reading :=
    match (do expect "let"; let _ ← ident; expect "="; expression : P Term).run words with
    | .ok (_,rest) => curve name rest
    | .error _ => go (one (words.head?.elim 0 (·.line)) (s!"curve {name}: {·}") words (Term.full <$> expression))

end Hence.Core.Spec.Surface
