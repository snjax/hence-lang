import token.VM

namespace Fixed
open Dispatch (flag Exit)
set_option maxRecDepth 32000
set_option maxHeartbeats 20000000

def atPC (e : Env) (st : Store) (fuel pc : Nat) :=
  exec live e fuel (runtime.drop pc) [e.input.sig] {} st []

theorem first (e : Env) (st : Store) (p : Program) (fuel : Nat) :
    exec p e (fuel+12) runtime [] {} st [] =
      let pc := (20 + (26 * (e.input.sig % 7)) % Dispatch.M) % Dispatch.M
      if pc ∈ p.targets then exec p e fuel (p.code.drop pc) [e.input.sig] {} st [] else .invalid := by rfl

def finish (e : Env) (st : Store) : Dispatch.Result → Out
  | .enter pc s => body e st pc s
  | .revert => .revert []
  | .invalid => .invalid

def staged (e : Env) (st : Store) (depth pc : Nat) (s : List Nat) :=
  finish e st (Dispatch.run Dispatch.erc20.im e.input depth pc s)

def block (e : Env) (pc : Nat) (s : List Nat) :=
  Dispatch.block e.input (Dispatch.fetch Dispatch.erc20.im pc) s

def exitAt (e : Env) (st : Store) (depth pc : Nat) : Exit → Out
  | .edge dest s => staged e st depth dest s
  | .next s => body e st (pc + (Dispatch.fetch Dispatch.erc20.im pc).length) s
  | .revert => .revert []
  | .invalid => .invalid

theorem step (e : Env) (st : Store) (depth pc : Nat) (s : List Nat) :
    staged e st (depth+1) pc s = exitAt e st depth pc (block e pc s) := by
  unfold staged block
  rw [Dispatch.run]
  cases Dispatch.block e.input (Dispatch.fetch Dispatch.erc20.im pc) s <;> rfl

-- Push the continuation through the tests actually encountered on a path.
-- The separate dispatcher correctness theorem gives these tests their ABI meaning.
def guards (e : Env) (size count : Nat) (ok fail : α) : α :=
  if e.input.value = 0 then
    if flag (e.input.size < size) = 0 then
      if count = 0 then ok else
        if e.input.load 4 >>> 160 = 0 then
          if count = 1 then ok else
            if e.input.load 36 >>> 160 = 0 then ok else fail
        else fail
    else fail
  else fail

theorem through (e : Env) (size count : Nat) (ok fail : α) (f : α → β) :
    f (guards e size count ok fail) = guards e size count (f ok) (f fail) := by
  simp only [guards,apply_ite f]

theorem guardStep (e : Env) (st : Store) (pc size count : Nat)
    (h : block e pc [e.input.sig] =
      guards e size count (.next [e.input.sig]) (.edge 16 [e.input.sig])) :
    staged e st 2 pc [e.input.sig] = guards e size count
      (body e st (pc + (Dispatch.fetch Dispatch.erc20.im pc).length) [e.input.sig]) (.revert []) := by
  rw [step,h,through (f := exitAt e st 1 pc)]
  rfl

theorem gate380 (e : Env) (st : Store) :
    staged e st 2 380 [e.input.sig] = atPC e st 174 380 := by
  rw [guardStep e st 380 36 1 (by rfl)]
  rfl

theorem gate419 (e : Env) (st : Store) :
    staged e st 2 419 [e.input.sig] = atPC e st 174 419 := by
  rw [guardStep e st 419 68 1 (by rfl)]
  rfl

theorem gate542 (e : Env) (st : Store) :
    staged e st 2 542 [e.input.sig] = atPC e st 174 542 := by
  rw [guardStep e st 542 100 2 (by rfl)]
  rfl

theorem gate237 (e : Env) (st : Store) :
    staged e st 2 237 [e.input.sig] = atPC e st 174 237 := by
  rw [guardStep e st 237 4 0 (by rfl)]
  rfl

theorem gate673 (e : Env) (st : Store) :
    staged e st 2 673 [e.input.sig] = atPC e st 169 673 := by
  rw [guardStep e st 673 68 1 (by rfl)]
  rfl

theorem gate281 (e : Env) (st : Store) :
    staged e st 2 281 [e.input.sig] = atPC e st 174 281 := by
  rw [guardStep e st 281 4 0 (by rfl)]
  rfl

theorem gate297 (e : Env) (st : Store) :
    staged e st 2 297 [e.input.sig] = atPC e st 169 297 := by
  rw [guardStep e st 297 4 0 (by rfl)]
  rfl

theorem gate313 (e : Env) (st : Store) :
    staged e st 2 313 [e.input.sig] = atPC e st 174 313 := by
  rw [guardStep e st 313 68 2 (by rfl)]
  rfl

theorem gate202 (e : Env) (st : Store) :
    staged e st 2 202 [e.input.sig] = atPC e st 169 202 := by
  rw [guardStep e st 202 4 0 (by rfl)]
  rfl

theorem edge (e : Env) (st : Store) (pc dst : Nat) (s : List Nat) :
    exitAt e st 2 pc (.edge dst s) = staged e st 2 dst s := by rfl

theorem route0 (e : Env) (st : Store) :
    atPC e st 180 20 = staged e st 3 20 [e.input.sig] := by
  have raw : block e 20 [e.input.sig] =
      (if flag (0x70a08231 = e.input.sig) = 0 then
        .revert else .edge 380 [e.input.sig]) := by rfl
  rw [step,raw]
  simp only [apply_ite (exitAt e st 2 20),edge,gate380]
  rfl

theorem route1 (e : Env) (st : Store) :
    atPC e st 180 46 = staged e st 3 46 [e.input.sig] := by
  have raw : block e 46 [e.input.sig] =
      (if flag (0x095ea7b3 = e.input.sig) = 0 then
        .revert else .edge 419 [e.input.sig]) := by rfl
  rw [step,raw]
  simp only [apply_ite (exitAt e st 2 46),edge,gate419]
  rfl

theorem route2 (e : Env) (st : Store) :
    atPC e st 180 72 = staged e st 3 72 [e.input.sig] := by
  have raw : block e 72 [e.input.sig] =
      (if flag (0x23b872dd = e.input.sig) = 0 then
        .revert else .edge 542 [e.input.sig]) := by rfl
  rw [step,raw]
  simp only [apply_ite (exitAt e st 2 72),edge,gate542]
  rfl

theorem route3 (e : Env) (st : Store) :
    atPC e st 180 98 = staged e st 3 98 [e.input.sig] := by
  have raw : block e 98 [e.input.sig] =
      (if flag (0x06fdde03 = e.input.sig) = 0 then
        (if flag (0xa9059cbb = e.input.sig) = 0 then
        .revert else .edge 673 [e.input.sig]) else .edge 237 [e.input.sig]) := by rfl
  rw [step,raw]
  simp only [apply_ite (exitAt e st 2 98),edge,gate237,gate673]
  rfl

theorem route4 (e : Env) (st : Store) :
    atPC e st 180 124 = staged e st 3 124 [e.input.sig] := by
  rfl

theorem route5 (e : Env) (st : Store) :
    atPC e st 180 150 = staged e st 3 150 [e.input.sig] := by
  have raw : block e 150 [e.input.sig] =
      (if flag (0x313ce567 = e.input.sig) = 0 then
        (if flag (0x18160ddd = e.input.sig) = 0 then
        .revert else .edge 297 [e.input.sig]) else .edge 281 [e.input.sig]) := by rfl
  rw [step,raw]
  simp only [apply_ite (exitAt e st 2 150),edge,gate281,gate297]
  rfl

theorem route6 (e : Env) (st : Store) :
    atPC e st 180 176 = staged e st 3 176 [e.input.sig] := by
  have raw : block e 176 [e.input.sig] =
      (if flag (0xdd62ed3e = e.input.sig) = 0 then
        (if flag (0x95d89b41 = e.input.sig) = 0 then
        .revert else .edge 202 [e.input.sig]) else .edge 313 [e.input.sig]) := by rfl
  rw [step,raw]
  simp only [apply_ite (exitAt e st 2 176),edge,gate313,gate202]
  rfl

theorem route (e : Env) (st : Store) (i : Nat) (hi : i < 7) :
    (if Dispatch.erc20.plan.dest i ∈ live.targets then
      atPC e st 180 (Dispatch.erc20.plan.dest i) else Out.invalid) =
    staged e st 3 (Dispatch.erc20.plan.dest i) [e.input.sig] := by
  have hi' : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
  rcases hi' with h|h|h|h|h|h|h <;> subst i
  · exact route0 e st
  · exact route1 e st
  · exact route2 e st
  · exact route3 e st
  · exact route4 e st
  · exact route5 e st
  · exact route6 e st

theorem direct (e : Env) (st : Store) : run e st = call e st := by
  have start : call e st = staged e st 4 0 [] := by
    unfold call staged
    cases Dispatch.run Dispatch.erc20.im e.input 4 0 [] <;> rfl
  rw [start,step,show block e 0 [] = Dispatch.erc20.plan.head e.input from
    Dispatch.erc20.certified.start _]
  exact (first e st live 180).trans (route e st _ (Nat.mod_lt e.input.sig (by decide : 0 < 7)))

#print axioms direct
end Fixed
