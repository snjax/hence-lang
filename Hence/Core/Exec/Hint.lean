import Hence.Core.Exec.Once
import Lean.Data.Json

/-! Reads the loop annotations of `hints.json`, see design/CoreHints.md. The
result is only a proposal, so nothing here has to be right. -/
namespace Hence.Core.Exec.Hint
open Lean

/-- The words of a cut point that an annotation speaks about, by name. -/
structure Env where
  known : List (String × Json)
  sites : Array Site := #[]

abbrev M := StateT Env (Except String)

/-- A slot that is known from the call: a number, a place of the call, or both joined by OR. -/
def slot : Json → Except String W
  | .arr #[.str "arg",i] => return .word .data (4+32*(← i.getNat?))
  | .arr #[.str "caller"] => return .caller
  | .arr #[.str "or",a,b] => return .mkBin .or (← slot a) (← slot b)
  | j => return .lit (← j.getNat?)

def site : Json → Except String Site
  | .arr #[.str "stack",i] => return .stack (← i.getNat?)
  | .arr #[.str "memory",i] => return .memory (← i.getNat?)
  | .arr #[.str "split",.arr #[.str "stack",i]] => return .oldStack (← i.getNat?)
  | .arr #[.str "split",.arr #[.str "memory",i]] => return .oldMemory (← i.getNat?)
  | .arr #[.str "split",.arr #[.str "store",i]] => return .oldStore (← slot i)
  | .arr #[.str "split",.arr #[.str "field",i,shift,bits]] => return .oldField (← slot i) (← shift.getNat?) (← bits.getNat?)
  | .arr #[.str "arg",i] => return .word (.word .data (4+32*(← i.getNat?)))
  | .arr #[.str "callvalue"] => return .word .value
  | .arr #[.str "caller"] => return .word .caller
  | .arr #[.str "self"] => return .word .self
  | .arr #[.str "timestamp"] => return .word .time
  | .arr #[.str "code",i,n] => return .word (W.cut (.word .code (← i.getNat?)) 0 (← n.getNat?))
  | j => throw s!"no place: {j.compress}"

def arg (s : Site) : M Num := do
  let e ← get
  match e.sites.idxOf? s with
  | some i => return .arg i
  | none => set {e with sites := e.sites.push s}; return .arg e.sites.size

def hex (s : String) : Option Nat :=
  if !s.startsWith "0x" then none else
    (s.drop 2).toString.toList.foldlM (init := 0) fun n c =>
      if c.isDigit then some (16*n + c.toNat - '0'.toNat)
      else if 'a' ≤ c ∧ c ≤ 'f' then some (16*n + 10 + c.toNat - 'a'.toNat) else none

def ops : List (String × NumOp) := [("+",.add),("-",.sub),("*",.mul),("/",.div),("%",.mod),("^",.pow),("min",.min),
  ("max",.max)]
/-- Operations of the machine are computed modulo 2^256. -/
def machine : List (String × NumOp) := [("add",.add),("mul",.mul),("div",.div),("mod",.mod)]
def rels : List (String × Rel) := [("<=",.le),("<",.lt),("=",.eq)]

mutual
partial def num (j : Json) : M Num := do
  if let .ok n := j.getNat? then return .lit n
  match j with
  | .str "?n" => return .it
  | .str s =>
    if let some n := hex s then return .lit n
    match (← get).known.lookup s with
    | some e => if e == j then throw s!"no place for {s}" else num e
    | none => throw s!"no place for {s}"
  | .arr xs =>
    let some h := xs[0]?.bind (·.getStr?.toOption) | throw s!"no number: {j.compress}"
    let rest := xs.toList.drop 1
    if ["stack","memory","split","arg","callvalue","caller","self","timestamp","code"].contains h then return ← arg (← site j)
    if h == "ite" then
      let [c,a,b] := rest | throw "ite"
      match ← law c with
      | .rel r x y => return .test r x y (← num a) (← num b)
      | .not (.rel r x y) => return .test r x y (← num b) (← num a)
      | _ => throw "a choice needs one comparison"
    if h == "shl" then
      let [k,x] := rest | throw "shl"
      return .op .mod (.op .mul (← num x) (.op .pow (.lit 2) (← num k))) (.lit (2^256))
    if h == "shr" then
      let [k,x] := rest | throw "shr"
      return .op .div (← num x) (.op .pow (.lit 2) (← num k))
    let some o := ops.lookup h <|> machine.lookup h | throw s!"unknown operation {h}"
    let first :: more ← rest.mapM num | throw "no operands"
    let e := more.foldl (.op o) first
    return if (ops.lookup h).isSome || h == "div" || h == "mod" then e else .op .mod e (.lit (2^256))
  | _ => throw s!"no number: {j.compress}"

partial def law (j : Json) : M Law := do
  let .arr xs := j | throw s!"no condition: {j.compress}"
  let some h := xs[0]?.bind (·.getStr?.toOption) | throw s!"no condition: {j.compress}"
  let rest := xs.toList.drop 1
  match h, rest with
  | "and", first :: more => more.foldlM (init := ← law first) fun a b => return .and a (← law b)
  | "or", first :: more => more.foldlM (init := ← law first) fun a b => return .or a (← law b)
  | "not", [a] => return .not (← law a)
  | "=>", [a,b] => return .or (.not (← law a)) (← law b)
  -- `x` is the last number that passes the test
  | "last", [t,h,x] => do
    let x ← num x
    return .halving (← law t) (← num h) x (.op .add x (.lit 1))
  | "!=", [a,b] => return .not (.rel .eq (← num a) (← num b))
  | _, [a,b] => match rels.lookup h with
    | some r => return .rel r (← num a) (← num b)
    | none => throw s!"unknown condition {h}"
  | _, _ => throw s!"unknown condition {j.compress}"
end

/-- A measure. `["clog", x]` says that each round at least halves `x`. -/
def rank : Json → M Rank
  | .arr #[.str "clog",x] => return .clog (← num x)
  | x => return .num (← num x)

def list (j : Json) (k : String) : List Json := ((j.getObjVal? k >>= (·.getArr?)).toOption.getD #[]).toList

/-- `newton degree=2 order=1 …` -/
def options (s : String) : String × List (String × Nat) :=
  match s.splitOn " " with
  | [] => ("",[])
  | h :: r => (h,r.filterMap fun p => match p.splitOn "=" with
    | [k,v] => v.toNat?.map ((k,·))
    | _ => none)

/-- Words of memory that change on the way to a cut. -/
def clobbers (cut : Json) : Except String (List Site) :=
  return (← (list cut "clobbers").mapM fun r => do
    let .arr #[a,b] := r | throw "clobbers"
    let (a,b) := (← a.getNat?,← b.getNat?)
    return (List.range ((b-a+31)/32)).map fun i => Site.memory (a+32*i)).flatten

/-- The branch whose paths go on as one from the cut, and the gas that they use up to there. -/
def split (cut : Json) (c : Cut) : Cut :=
  match cut.getObjValAs? Nat "split", cut.getObjValAs? Nat "arms" with
  | .ok pc, .ok arms => {c with split := some pc, arms}
  | _, _ => c

/-- The annotated head of one loop. Without a price in the hints it is still to be found. -/
def head (cut loop : Json) : Except String Cut := do
  let vars ← (list cut "vars").mapM fun v => return (← v.getObjValAs? String "name",← v.getObjVal? "at")
  let sites := (← vars.mapM fun (_,p) => site p) ++ (← clobbers cut)
  let where_ := match loop.getObjVal? "where" with
    | .ok (.obj o) => o.toList
    | _ => []
  let named := vars.filter fun (n,_) => !n.startsWith "_"
  let solver := options ((loop.getObjValAs? String "solver").toOption.getD "")
  let main : M (Law × Rank × Nat) := do
    let bound := (loop.getObjValAs? Nat "bound").toOption
    let mut own := Law.yes
    for i in list loop "invariant" do
      let l ← law i
      own := if own = .yes then l else .and own l
    -- the solver's own part comes last, where the tactic finds it
    let both := fun (l : Law) => if own = .yes then l else .and own l
    let curve : M (List Num × Num × Num) := do
      let c ← loop.getObjVal? "constraint"
      let below ← (list c "below").mapM num
      let above ← (list c "above").mapM num
      return (below,above[1]?.getD (.lit 0),above[0]?.getD (.lit 0))
    let ends : M (Num × Num) := do
      let [(lo,_),(hi,_)] := named | throw "a search has two bounds"
      return (← num (.str lo),← num (.str hi))
    match solver.1 with
    | "octave" => do
      let (p,m,c) ← curve
      let (lo,hi) ← ends
      let top ← loop.getObjValAs? Nat "top"
      return (both (.octave p m c (.lit top) lo hi),.clog (.op .sub hi lo),bound.getD (top.log2+1))
    | "bisect" => do
      let test ← law (← loop.getObjVal? "test")
      let (lo,hi) ← ends
      let top ← loop.getObjValAs? Nat "top"
      return (both (.halving test (.lit top) lo hi),.clog (.op .sub hi lo),bound.getD (top.log2+1))
    | "power" => do
      -- the words of the product, then those of the square if there is one, then the exponent that is left
      let (b,_,n) ← curve
      let some b := b[0]? | throw "a power has a base"
      let xs ← named.mapM fun (n,_) => num (.str n)
      let some left := xs.getLast? | throw "a power counts its rounds"
      let join := fun (ws : List Num) => match ws.zipIdx with
        | [] => Num.lit 0
        | first :: more => more.foldl (fun e (y,i) => .op .add e (.op .mul (.lit (2^(256*i))) y)) first.1
      let some n' := bound | throw "a loop needs a bound"
      match (loop.getObjValAs? Nat "top").toOption with
      | none => return (both (.power b n (join xs.dropLast) left),.num left,n')
      | some cap =>
        let k := (xs.length-1)/2
        return (both (.capped b n (.lit cap) (join (xs.take k)) (join ((xs.drop k).take k)) left),
          .clog (.op .add left (.lit 1)),n')
    | "division" => do
      let some n := bound | throw "a loop needs a bound"
      let (.rel .eq a (.op .add (.op .mul q b) r)) := own | throw "a division keeps dividend = quotient * divisor + rest"
      return (.quotient a b q r,.division b r,n)
    | "newton" => do
      let (p,m,c) ← curve
      let xs ← named.mapM fun (n,_) => num (.str n)
      let first :: more := xs.zipIdx | throw "no unknown"
      let x := more.foldl (fun e (y,i) => .op .add e (.op .mul (.lit (2^(256*i))) y)) first.1
      let get := fun (k : String) => (solver.2.lookup k).getD 0
      let size := Law.rel .le x (.lit (2^(get "bits" - 1)))
      return (.and (if own = .yes then size else .and own size) (.top p m c x),
        .newton (get "degree") (get "order") (get "precision") p m c x,bound.getD (get "rounds" + 1))
    | "" => do
      let some n := bound | throw "a loop needs a bound"
      return (own,← rank (← loop.getObjVal? "measure"),n)
    | name => throw s!"there is no rule for the loops of the solver '{name}'"
  let ((law,rank,bound),env) ← main.run {known := vars ++ where_}
  return split cut {pc := ← cut.getObjValAs? Nat "pc", vars := sites, args := env.sites.toList, law, rank, bound,
                    price := (loop.getObjValAs? Nat "price").toOption.getD 0}

/-- A join that names what the code has computed. Control never returns to it, so
it costs nothing and its law is shown once. Later conditions see only the law. -/
def value (cut : Json) : Except String Cut := do
  let vars ← (list cut "vars").mapM fun v => return (← v.getObjValAs? String "name",← v.getObjVal? "at")
  let where_ := match cut.getObjVal? "where" with
    | .ok (.obj o) => o.toList
    | _ => []
  let sites := (← vars.mapM fun (_,p) => site p) ++ (← clobbers cut)
  let main : M Law := (list cut "law").foldlM (init := .yes) fun own i => do
    let l ← law i
    return if own = .yes then l else .and own l
  let (law,env) ← main.run {known := vars ++ where_}
  return split cut {pc := ← cut.getObjValAs? Nat "pc", vars := sites, args := env.sites.toList, law, rank := .num (.lit 0),
                    bound := 0, price := 0}

/-- The functions of a hint file with the loops and joins inside of them. -/
def routines (text : String) : Except String (List Routine) := do
  let j ← Json.parse text
  (list j "functions").mapM fun f => do
    let name ← f.getObjValAs? String "name"
    let own := (list j "cuts").filter fun c => (c.getObjValAs? String "method").toOption == some name
    -- the return address lies above the arguments
    return {name, entry := ← f.getObjValAs? Nat "entry", arity := (list f "stack").length-1
            cuts := own.filterMap fun c => (c.getObjValAs? Nat "pc").toOption}

/-- All loops of a hint file. -/
def cuts (text : String) : Except String (List Cut) := do
  let j ← Json.parse text
  let joins := (list j "cuts").filter fun c => (c.getObjValAs? String "kind").toOption == some "join" &&
    (!(list c "law").isEmpty || (c.getObjVal? "arms").toOption.isSome)
  let values ← joins.mapM value
  let loops ← (list j "loops").mapM fun l => do
    let id ← l.getObjValAs? String "cut"
    let some c := (list j "cuts").find? fun c => (c.getObjValAs? String "id").toOption == some id | throw s!"no cut {id}"
    match head c l with
    | .ok c => return c
    | .error e => throw s!"{id}: {e}"
  -- behind the first instruction of a function stands what it takes for granted about its arguments
  let granted ← (list j "functions").filterMapM fun f => do
    let laws := list f "granted"
    let entry ← f.getObjValAs? Nat "entry"
    if laws.isEmpty || (loops ++ values).any (·.pc == entry+1) then return none
    let main : M Law := laws.foldlM (init := .yes) fun own i => do
      let l ← law i
      return if own = .yes then l else .and own l
    let (law,env) ← main.run {known := []}
    return some ({pc := entry+1, vars := [], args := env.sites.toList, law, rank := .num (.lit 0), bound := 0, price := 0} : Cut)
  -- terms inside of a function look the same for all callers if its arguments have names
  let entries := ((← routines text).filter fun r => !r.cuts.isEmpty && r.arity > 0).map fun r =>
    ({pc := r.entry, vars := [], args := [], law := .yes, rank := .num (.lit 0), bound := 0, price := 0
      names := (List.range r.arity).map (· + 1)} : Cut)
  return loops ++ values ++ granted ++ entries

/-- What the methods of a library may expect of their arguments. Here `arg i` is the argument `i`. -/
def needs (text : String) : Except String (List (String × Law)) := do
  let j ← Json.parse text
  (list j "requires").mapM fun m => do
    let words ← m.getObjValAs? Nat "words"
    let sites := (Array.range words).map fun i => Site.word (.word .data (4+32*i))
    let main : M Law := (list m "law").foldlM (init := .yes) fun own i => do
      let l ← law i
      return if own = .yes then l else .and own l
    let (l,env) ← main.run {known := [], sites}
    if env.sites.size ≠ words then throw "a library knows only its arguments"
    return (← m.getObjValAs? String "signature",l)

/-- For each method of a library a number above every result, in the arguments. -/
def beyond (text : String) : Except String (List (String × Num)) := do
  let j ← Json.parse text
  (list j "requires").mapM fun m => do
    let words ← m.getObjValAs? Nat "words"
    let sites := (Array.range words).map fun i => Site.word (.word .data (4+32*i))
    let (n,env) ← (num (← m.getObjVal? "beyond")).run {known := [], sites}
    if env.sites.size ≠ words then throw "a library knows only its arguments"
    return (← m.getObjValAs? String "signature",n)

/-- The places in the code that ask a library, each with the method. -/
def asks (text : String) : Except String (List (Nat × String)) := do
  (list (← Json.parse text) "asks").mapM fun c => return (← c.getObjValAs? Nat "pc",← c.getObjValAs? String "signature")

end Hence.Core.Exec.Hint
