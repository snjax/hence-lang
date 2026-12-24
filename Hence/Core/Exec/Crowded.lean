import Hence.Core.Exec.Run

/-! Methods with more ways through them than the engine can prove.

Each way through the branches of a method is proved on its own. Branches in a row multiply: ten of them make 1024 ways. Such a
proof takes hours. So the ways are counted before, and the report names the branches. The paths of the code are counted as well,
since a package can hold other code than the compiler writes. Both counts are the same on every machine. No theorem depends on
them. -/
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

/-- The most ways through one method. So many take some twenty minutes. The methods of the corpus have at most eight. -/
def Spec.Method.most : Nat := 1024

/-- What to say about a method with too many ways, and the line of its first branch. -/
def Spec.Method.crowded (m : Spec.Method) : Option (Nat × String) := do
  let (go,done) := m.body.ways
  let n := go + done
  guard (n > most)
  let lines := m.body.forks.eraseDups
  let shown := ", ".intercalate ((lines.take 12).map toString) ++ (if lines.length > 12 then ", …" else "")
  return (lines.headD m.line,s!"there are {n} ways through the branches in lines {shown}, and the engine proves each of them on its own. It takes at most {most} for one method")

/-- The most paths of the code from one entry. -/
def Exec.crowd : Nat := 8192

/-- How many of `left` paths remain without those that `Exec.walk` lists from `s`, and 0 if there are more than that. It stops
there, so it also ends for code with 2^100 paths. -/
def Exec.spare (c : Code) : Nat → Nat → Bool → List Loop → Sym → Nat
  | _, 0, _, _, _ => 0
  | 0, left, _, _, _ => left
  | n+1, left+1, hot, hs, s =>
    match if hot then none else c.cutAt s.pc with
    | some k =>
      if (returns s hs).isSome then left else
      if k.passed then spare c n (left+1) true hs (s.named k.names) else
      match s.arrive k with
      | .ok (h,_) => spare c n left true (h :: hs) h.head
      | .error _ => left+1
    | none =>
    match symStep c s with
    | .stuck _ => left+1
    | .stop .. => left
    | .ask q =>
      let both (hs : List Loop) :=
        spare c n (spare c n (left+1) true hs (s.assume (q.fact true))) true hs (s.assume (q.fact false))
      match s.parting c n hs with
      | some h => spare c n (both (h :: hs)) true (h.begin :: hs) h.head
      | none => both hs
    | .gas => spare c n (left+1) false hs s.reading
    | .call cost t => spare c n (if t.opens then left else left+1) false hs (s.pay cost t)
    | .make cost t => spare c n (left+1) false hs (s.pay cost t)
    | .aid cost guard _ _ t => spare c n left false hs (s.lend cost guard t)
    | .go cost guard t => spare c n (left+1) false hs (s.charge cost guard t).tidy

/-- `Exec.exec`, but not for code with too many paths. A path that cannot be followed is not counted, and `exec` says why. -/
def Exec.listed (c : Code) (fuel : Nat) (s : Sym) : Except String (List Leaf) :=
  if spare c fuel (crowd+1) false [] s = 0 then
    .error s!"there are more than {crowd} paths through it, and the engine proves each of them on its own"
  else exec c fuel s

end Hence.Core
