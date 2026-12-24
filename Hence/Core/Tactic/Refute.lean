import Hence.Core.Tactic.Loop

/-! Search for a small counterexample to an open condition. -/
namespace Hence.Core.Tactic
open Lean Meta

namespace Refute

structure Example where
  values : Array (Expr × Nat)
  sampled : Bool
  /-- Whether every fact about numbers was evaluated, and none of them only on some numbers. Then nothing that
  uses these facts proves the goal. -/
  exact : Bool := false

/-- A smallest example found within the given number of runs. The work is limited by the number of
values that are chosen, and it ends when many choices satisfy all facts and the goal as well, unless
it is `known` that there is an example. A fact about all numbers is tested on many of them each time, so there is
a limit in thousands of heartbeats as well, about 4000 in a second. A run computes with numbers only, where nobody
looks at the heartbeats, so they are read before each run and before each new try in it. The clock ends only a search that takes many times
longer than its heartbeats say. Without an example the search for a proof goes on, so no proof is lost by it.
`near` are the values of an example for a part of the goal. They are tried first. -/
def search (hyps : Array Expr) (goal : Expr) (runs : Nat := 3000) (known := false) (limit : Nat := 40000)
    (near : Array (Expr × Nat) := #[]) : MetaM (Option Example) :=
  Verify.stage "search for a counterexample" do
  let p ← try setup hyps goal catch _ => return none
  if p.atoms.size ≥ frame || p.order.size < p.atoms.size then return none
  -- A solver has finished or not: half of the runs take the solution, the others a number above it. When only
  -- one of the two agrees with the facts, the later runs do not try the other.
  let above := p.released
  let result (ρ : Env) : Example := {values := p.atoms.mapIdx (fun i a => (a,ρ[i]!)), sampled := p.sampled, exact := !p.loose && !p.guessed}
  unless near.isEmpty do
    if let some ρ := (p.recall #[Ordered.Map.ofArray near])[0]? then return some (result (shrink p ρ))
  let mut fits := (false,false)
  let mut best : Option (Nat × Env) := none
  let mut found := 0
  let mut agree := 0
  let stop := (← IO.monoMsNow) + 100000
  let begun ← IO.getNumHeartbeats
  let most := (← readThe Core.Context).maxHeartbeats
  for seed in [0:min runs (runs*8/(p.order.size+1)+1)] do
    if seed % 64 == 0 then Core.checkInterrupted
    if (← IO.monoMsNow) > stop then break
    let now ← IO.getNumHeartbeats
    if now - begun > 1000*limit then break
    if most != 0 && now - (← readThe Core.Context).initHeartbeats > most then break
    let last := if seed < 40 || fits.1 == fits.2 then seed % 2 == 0 else fits.1
    let p := if last then p else above
    if let some ρ ← attemptWithin p (begun+1000*limit) seed then
      fits := if last then (true,fits.2) else (fits.1,true)
      if p.goal.run ρ then
        agree := agree+1
        if !known && agree ≥ runs/20 then break
        continue
      let some ρ := valid p ρ | continue
      let ρ := shrink p ρ
      let size := ρ.foldl (fun a v => a+v.log2+min v 3) 0
      if best.all (size < ·.1) then best := some (size,ρ)
      found := found+1
      if found ≥ 2 then break
  let some (_,ρ) := best | return none
  return some (result ρ)

/-- Why no example can be looked for: the goal or a fact cannot be evaluated. -/
def unreadable? (hyps : Array Expr) (goal : Expr) : MetaM (Option MessageData) := do
  try discard <| setup hyps goal; return none catch e => return some e.toMessageData

/-- A short form for numbers near powers. -/
def show? (n : Nat) : String := Id.run do
  if n < 2^40 then return toString n
  for k in [n.log2,n.log2+1] do
    for (d,s) in [(0,""),(1,"-1"),(2,"-2")] do if n+d = 2^k then return s!"2^{k}{s}"
    if n = 2^k+1 then return s!"2^{k}+1"
  let ten := (toString n).length-1
  if n = 10^ten then return s!"10^{ten}"
  return toString n

end Refute
end Hence.Core.Tactic
