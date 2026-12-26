import Hence.Core.Exec.Run

/-! Methods with more ways through them than the engine can prove.

Each way through the branches of a method is proved on its own. Branches in a row multiply: ten of them make 1024 ways. A
method that changes the accounts of several people multiplies too, since any of them may be the same person: for three people
there are five cases, for eight 4140. Such a proof takes hours. So the cases are counted before, and the report names the lines.
The paths of the code are counted as well, since a package can hold other code than the compiler writes. All counts are the same
on every machine. No theorem depends on them. -/
namespace Hence.Core

/-- How many ways go on behind a block, and how many end in it. -/
def Spec.Body.ways : Spec.Body → Nat × Nat
  | .stop => (1,0)
  | .ret _ => (0,1)
  | .step _ _ _ rest => rest.ways
  | .branch _ _ yes no rest =>
    let (go,done) := yes.ways
    let (go',done') := no.ways
    let (on,last) := rest.ways
    ((go+go')*on,done+done'+(go+go')*last)
  | .inline _ _ _ _ body rest =>
    let (go,done) := body.ways
    let (on,last) := rest.ways
    ((go+done)*on,(go+done)*last)

/-- The lines of the branches. -/
def Spec.Body.forks : Spec.Body → List Nat
  | .stop | .ret _ => []
  | .step _ _ _ rest => rest.forks
  | .branch line _ yes no rest => line :: (yes.forks ++ no.forks ++ rest.forks)
  | .inline _ _ _ _ body rest => body.forks ++ rest.forks

/-- The most cases of one method. So many ways take some twenty minutes, and entries that can be the same take longer, since
one path has to prove all their combinations. The methods of the corpus have at most 64 cases. -/
def Spec.Method.most : Nat := 1024

/-! ### Entries that can be the same -/

/-- In how many ways `n` entries can coincide. -/
def Spec.coincidences (n : Nat) : Nat :=
  [1,1,2,5,15,52,203,877,4140,21147,115975,678570][n]?.getD 4213597

/-- A value on a way through a method: its name, if it is an argument that can be any number or the caller, and the names of all
that it depends on. -/
structure Spec.Root where
  name : Option String := none
  from_ : List String := []
  deriving Inhabited

/-- What a way through a method has written, by line, table and the names of the keys, and what its conditions compare. -/
structure Spec.Passage where
  writes : List (Nat × String × List String) := []
  ties : List (List String) := []
  deriving Inhabited

partial def Spec.Expr.root (env : List Spec.Root) : Spec.Expr → Spec.Root
  | .lit _ => {}
  | .var i => env[i]?.getD {from_ := ["?"]}
  | .ctx .sender => {name := some "caller", from_ := ["caller"]}
  | .ctx a => {from_ := [reprStr a]}
  | .read t ks => {from_ := (("table " ++ t) :: ks.flatMap fun k => (k.root env).from_).eraseDups}
  | .op _ x y => {from_ := ((x.root env).from_ ++ (y.root env).from_).eraseDups}
  | .ite c x y => {from_ := ((c.root env).from_ ++ (x.root env).from_ ++ (y.root env).from_).eraseDups}

/-- All ways through a block, with the values that each returns, if it does. Their number is that of `ways`. -/
partial def Spec.Body.passages (env : List Spec.Root) (t : Spec.Passage) : Spec.Body → List (Option (List Spec.Root) × Spec.Passage)
  | .stop => [(none,t)]
  | .ret es => [(some (es.map (·.root env)),t)]
  | .step line _ s rest =>
    let tie (e : Spec.Expr) : Spec.Passage := {t with ties := (e.root env).from_ :: t.ties}
    let answers (n : Nat) (es : List Spec.Expr) := List.replicate n {from_ := ("answer" :: es.flatMap fun e => (e.root env).from_).eraseDups}
    match s with
    | .bind e => rest.passages (env ++ [e.root env]) t
    | .choose _ e => rest.passages (env ++ [{from_ := (e.root (env ++ [{from_ := ["answer"]}])).from_}]) t
    | .require e _ => rest.passages env (tie e)
    | .write table ks _ => rest.passages env <| match ks.mapM fun k => (k.root env).name with
      | some names => {t with writes := t.writes ++ [(line,table,names)]}
      | none => t
    | .emit .. => rest.passages env t
    | .send _ _ _ during _ => rest.passages env (if during.isEmpty then t else {t with writes := []})
    -- a call that leaves methods open settles what was written before it
    | .call to m es _ _ during _ => rest.passages (env ++ answers (Spec.flat m.outputs).length (to :: es)) (if during.isEmpty then t else {t with writes := []})
    | .create _ _ es _ _ => rest.passages (env ++ answers 1 es) t
  | .branch _ test yes no rest =>
    let t := {t with ties := (test.root env).from_ :: t.ties}
    (yes.passages env t ++ no.passages env t).flatMap fun
      | (none,t) => rest.passages env t
      | done => [done]
  | .inline _ _ _ args body rest =>
    (body.passages (args.map (·.root env)) t).flatMap fun (vs,t) => rest.passages (env ++ vs.getD []) t

/-- The most entries of one table that this way writes and that can be the same, as far as this is plain: their keys are
arguments or the caller, and no condition compares two of them, not even through others. The lines of the writes come with it. -/
def Spec.Passage.meeting (t : Spec.Passage) : Nat × String × List Nat := Id.run do
  let mut groups : List (List String) := []
  for names in t.ties do
    let (near,far) := groups.partition (·.any names.contains)
    groups := (names ++ near.flatten).eraseDups :: far
  let apart (a b : String) := a != b && !groups.any fun g => g.contains a && g.contains b
  let mut best := (0,"",[])
  for table in (t.writes.map (·.2.1)).eraseDups do
    let mut places : List (Nat × List String) := []
    for (line,name,ks) in t.writes do
      if name == table && places.all fun (_,ks') => ks.length == ks'.length &&
          (ks.zip ks').all (fun (a,b) => a == b || apart a b) && (ks.zip ks').any (fun (a,b) => a != b) then
        places := places ++ [(line,ks)]
    if places.length > best.1 then best := (places.length,table,(places.map (·.1)).eraseDups)
  return best

/-- What to say about a method with too many cases, and the first line that is to blame. -/
def Spec.Method.crowded (m : Spec.Method) : Option (Nat × String) := do
  let shown (lines : List Nat) := (if lines.length > 1 then "lines " else "line ") ++ ", ".intercalate ((lines.take 12).map toString) ++
    (if lines.length > 12 then ", …" else "")
  let (go,done) := m.body.ways
  let ways := go + done
  let forks := m.body.forks.eraseDups
  if ways > most then
    return (forks.headD m.line,s!"there are {ways} ways through the branches in {shown forks}, and the engine proves each of them on its own. It takes at most {most} for one method. Divide the method, or write a branch that only chooses a number as a conditional value")
  let inputs := (Spec.flat m.inputs).zipIdx.map fun (slot,i) =>
    let name := s!"argument {i}"
    -- few values cannot all be different
    {name := if slot.ty.bound.all (2^32 ≤ ·) then some name else none, from_ := [name] : Spec.Root}
  let met := (m.body.passages inputs {}).map (·.2.meeting)
  let cases := (met.map fun x => Spec.coincidences x.1).sum
  guard (cases > most)
  let (n,table,lines) := met.foldl (fun a b => if b.1 > a.1 then b else a) (0,"",[])
  let along := if ways > 1 then s!", on up to {ways} ways through the branches in {shown forks}" else ""
  return (lines.headD m.line,s!"the {n} entries of {table} that {shown lines} writes can coincide in {Spec.coincidences n} ways{along}, and the engine proves each of these cases on its own. It takes at most {most} for one method. Let it handle fewer of them in one call or one in each call, or rule cases out by a condition that compares the keys")

/-- The most paths of the code from one entry. -/
def Exec.crowd : Nat := 8192

/-- What a refusal says about more paths than that. -/
def Exec.crowding : String := s!"there are more than {crowd} paths through it, and the engine proves each of them on its own"

/-- What the steps of one path may cost together. Each of them looks at all facts that the path has collected, so a step costs
as much as there are facts. A loop without an end can collect new ones in every round, and then its steps are few but dear. The
dearest path so far, one of ThreePool, costs 336145. -/
def Exec.patience : Nat := 2000000

/-- How many of `left` paths remain without those that `Exec.walk` lists from `s`, and 0 if there are more than that. It stops
there, so it also ends for code with 2^100 paths. It also stops at the first path that `walk` cannot follow, with the same
reason. `walk` has no answer then, but tries both sides of every branch before it says so. A path also ends here when it has
spent `coins`, see `Exec.patience`. -/
def Exec.spare (c : Code) : Nat → Nat → Nat → Bool → List Loop → Sym → Except String Nat
  | _, _, 0, _, _, _ => .ok 0
  | 0, _, _, _, _, s => .error s!"pc {s.pc}: step limit"
  | n+1, coins, left+1, hot, hs, s =>
    let price := 1 + s.path.length
    if coins < price then .error s!"pc {s.pc}: step limit" else
    let coins := coins - price
    match if hot then none else c.headAt s with
    | some k =>
      match returns s hs with
      | some (.ok _) => .ok left
      | some (.error e) => .error e
      | none =>
      if k.passed then spare c n coins (left+1) true hs (s.named k.names) else
      match s.arrive k with
      | .ok (h,_) => spare c n coins left true (h :: hs) h.head
      | .error e => .error e
    | none =>
    match symStep c s with
    | .stuck why => .error s!"pc {s.pc}: {why}"
    | .stop .. => .ok left
    | .ask q =>
      let both (hs : List Loop) :=
        match spare c n coins (left+1) true hs (s.assume (q.fact true)) with
        | .ok l => spare c n coins l true hs (s.assume (q.fact false))
        | .error e => .error e
      match s.parting c n hs with
      | some h => match both (h :: hs) with
        | .ok l => spare c n coins l true (h.begin :: hs) h.head
        | .error e => .error e
      | none => both hs
    | .gas => spare c n coins (left+1) false hs s.reading
    | .call cost t => spare c n coins (if t.opens then left else left+1) false hs (s.pay cost t)
    | .make cost t => spare c n coins (left+1) false hs (s.pay cost t)
    | .copy cost t => spare c n coins (left+1) false hs (s.pay cost t)
    | .aid cost guard _ _ t => spare c n coins left false hs (s.lend cost guard t)
    | .go cost guard t => spare c n coins (left+1) false hs ((s.charge cost guard t).tidy c)

/-- `Exec.exec`, but not for code with too many paths. If a path cannot be followed, the answer comes at once. It takes at most
`fuel` steps. -/
def Exec.listed (c : Code) (fuel : Nat) (s : Sym) : Except String (List Leaf) :=
  match spare c fuel patience (crowd+1) false [] s with
  | .error why => .error <| if why.endsWith "step limit" then
      s!"{why}, a path takes more than {fuel} steps or too much work. A loop is followed round by round here, and it may have no end" else why
  | .ok 0 => .error crowding
  | .ok _ => exec c fuel s

end Hence.Core
