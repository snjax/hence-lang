/- Shared pure lexer and contract header. No protocol state or ABI imports. -/
namespace Hence.DSL.BinarySource

/-- Normalize the legacy reserved type keyword. Only called on unquoted
    words, never on string contents, substrings or the original source bytes. -/
def keyword (s : String) : String := if s == "Nat" then "UInt" else s

private def push (word : List Char) (ts : List String) : List String :=
  if word.isEmpty then ts else keyword (String.ofList word.reverse) :: ts

private def lex : List Nat → List Char → List String → Except String (List String)
  | [], word, ts => .ok (push word ts).reverse
  | 33 :: 61 :: bs, word, ts => lex bs [] ("!=" :: push word ts)
  | 60 :: 61 :: bs, word, ts => lex bs [] ("<=" :: push word ts)
  | b :: bs, word, ts => do
    if b == 9 || b == 10 || b == 13 || b == 32 then
      return ← lex bs [] (push word ts)
    unless b < 128 do throw "expected ASCII"
    let c := Char.ofNat b
    if c.isAlphanum || c == '_' then return ← lex bs (c :: word) ts
    unless ['{','}','(',')',':',',','=','+','-','*','/','.','^'].contains c do
      throw "unexpected character in contract"
    lex bs [] (String.singleton c :: push word ts)

def identifier (s : String) : Bool :=
  match s.toList with
  | [] => false
  | c :: rest => (c.isAlpha || c == '_') && rest.all (fun t => t.isAlphanum || t == '_') &&
    !["contract", "external", "pure", "UInt", "Nat"].contains s

def header (raw : List Nat) : Except String (String × List String) := do
  unless raw.length ≤ 4096 do throw "contract exceeds 4096 bytes"
  let "contract" :: name :: "{" :: ts ← lex raw [] [] | throw "expected contract Name { ... }"
  unless identifier name && name.toList.head?.any Char.isAlpha do throw "invalid contract name"
  return (name, ts)

end Hence.DSL.BinarySource
