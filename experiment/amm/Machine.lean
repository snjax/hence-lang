import dispatch.Instances

/- Body fragment after Dispatch.run. Sufficient gas, aligned, full words only.
   Unmodelled operations, missing blocks and out-of-fuel are NOT reverts.
   Each destination is obtained by blocksFrom, checked on instruction boundaries.
   STATICCALLs use 36-byte calldata and a zeroed output buffer.
   Its oracle supplies success and the first 32 bytes, right-padded with zeros. -/
namespace AMM
open Dispatch (flag M)
abbrev Store := Nat → Nat
def put (s : Store) (k v : Nat) : Store := fun i => if i = k then v else s i
def word (bs : List Nat) := bs.foldl (fun a b => a*256+b) 0
def sub (x y : Nat) := (M + x - y) % M
def add (x y : Nat) := (x+y) % M
def mul (x y : Nat) := x*y % M

structure Frame where
  d : Dispatch.Input
  caller : Nat
  self : Nat
  time : Nat
  eth : Nat
  static : Bool
  hash1 : Nat → Nat
  hash2 : Nat → Nat → Nat
  codeSize : Nat → Nat
  balanceOf : Nat → Nat → Store → Bool × Nat
  query : Nat → Nat → Nat → Store → Bool × Nat

-- The call tree keeps the precise point at which control leaves the contract.
-- A reply includes local storage after possible callbacks. Logs in .ok are
-- local. Child logs and actual balance transfers belong to the environment.
structure Request where
  visible : Store
  target : Nat
  value : Nat
  selector : Option Nat
  args : List Nat
  static : Bool

structure Reply where
  success : Bool
  output : Nat
  storage : Store

structure Log where
  topics : List Nat
  data : List Nat

inductive Result where
  | ok (storage : Store) (output : List Nat) (events : List Log)
  | revert
  | fault
  | unsupported
  | call (msg : Request) (resume : Reply → Result)

structure Program where
  blocks : Dispatch.Image
  transferTopic : Nat
  buyTopic : Nat
  sellTopic : Nat

abbrev Step := List Nat → List Nat → Store → Store → List Log → Result

def branch (c : Nat) (yes no : Result) := if c = 0 then no else yes
def check (c : Nat) (next : Result) := branch c next .revert
def reject (c : Nat) (next : Result) := branch c .revert next
def write (e : Frame) (next : Result) := if e.static then Result.fault else next

def binary (op x y : Nat) : Option Nat :=
  match op with
  | 1 => some (add x y)
  | 2 => some (mul x y)
  | 3 => some (sub x y)
  | 4 => some (x / y)
  | 16 => some (flag (x < y))
  | 17 => some (flag (x > y))
  | 20 => some (flag (x = y))
  | 22 => some (x &&& y)
  | 23 => some (x ||| y)
  | 24 => some (x ^^^ y)
  | 27 => some ((y <<< x) % M)
  | 28 => some (y >>> x)
  | _ => none

def call (e : Frame) (s : Store) (addr value : Nat) (sig : Option Nat)
    (args : List Nat) (resume : Reply → Result) : Result :=
  if e.static && value != 0 then .fault
  else .call ⟨s,addr,value,sig,args,e.static⟩ resume

def step (p : Program) (e : Frame) (go : Step) : Step
  | [], _, _, _, _ => .unsupported
  | op :: tail, st, m, s, logs =>
    let next := fun stack => go tail stack m s logs
    let jump := fun pc stack => go (Dispatch.fetch p.blocks pc) stack m s logs
    match op, st with
    | 0, _ => .ok s [] logs
    | 21, x::r => next (flag (x = 0)::r)
    | 32, off::size::r =>
      if off % 32 != 0 then .unsupported else
      match size with
      | 32 => next (e.hash1 (m off)::r)
      | 64 => next (e.hash2 (m off) (m (off+32))::r)
      | _ => .unsupported
    | 48, _ => next (e.self::st)
    | 51, _ => next (e.caller::st)
    | 52, _ => next (e.d.value::st)
    | 53, off::r => next (e.d.load off::r)
    | 57, 0::4504::32::r => go tail r (put m 0 p.transferTopic) s logs
    | 57, 0::4472::32::r => go tail r (put m 0 p.buyTopic) s logs
    | 57, 0::4536::32::r => go tail r (put m 0 p.sellTopic) s logs
    | 59, x::r => next (e.codeSize x::r)
    | 66, _ => next (e.time::st)
    | 71, _ => next (e.eth::st)
    | 80, _::r => next r
    | 81, x::r => if x % 32 = 0 then next (m x::r) else .unsupported
    | 82, x::v::r => if x % 32 = 0 then go tail r (put m x v) s logs else .unsupported
    | 84, x::r => next (s x::r)
    | 85, x::v::r => write e (go tail r m (put s x v) logs)
    | 86, pc::r => jump pc r
    | 87, pc::c::r => branch c (jump pc r) (next r)
    | 90, _ =>
      match tail, st with
      | 250::t, addr::28::36::64::32::r =>
        if m 64 = 0 then
          let (ok,v) := if m 0 = 1889567281 then e.balanceOf addr (m 32) s
            else e.query addr (m 0 % 2^32) (m 32) s
          go t (ok.toNat::r) (put m 64 v) s logs
        else .unsupported
      | 241::t, addr::v::28::n::128::32::r =>
        if (n = 68 ∨ n = 100) ∧ m 128 = 0 then
          let args := if n = 68 then [m 32,m 64] else [m 32,m 64,m 96]
          call e s addr v (some (m 0 % 2^32)) args fun a =>
            go t (a.success.toNat::r) (put m 128 a.output) a.storage logs
        else .unsupported
      | _, _ => .unsupported
    | 91, _ => next st
    | 241, 0::addr::v::0::0::0::0::r =>
      call e s addr v none [] fun a => go tail (a.success.toNat::r) m a.storage logs
    | 243, off::32::_ => if off % 32 = 0 then .ok s [m off] logs else .unsupported
    | 243, 0::64::_ => .ok s [m 0,m 32] logs
    | 253, _::0::_ => .revert
    | _, _ =>
      if 95 ≤ op ∧ op ≤ 127 ∧ op-95 ≤ tail.length then
        go (tail.drop (op-95)) (word (tail.take (op-95))::st) m s logs
      else if 128 ≤ op ∧ op < 144 then
        match st[op-128]? with
        | some x => next (x::st)
        | none => .unsupported
      else if 144 ≤ op ∧ op < 160 then
        match st, st[op-143]? with
        | x::r, some y => next (y::r.set (op-144) x)
        | _, _ => .unsupported
      else if 160 ≤ op ∧ op ≤ 164 then
        match st with
        | off::size::r =>
          if off % 32 = 0 ∧ size % 32 = 0 ∧ op-160 ≤ r.length then
            let ev := Log.mk (r.take (op-160)) ((List.range (size/32)).map fun i => m (off+32*i))
            write e (go tail (r.drop (op-160)) m s (logs ++ [ev]))
          else .unsupported
        | _ => .unsupported
      else match st with
        | x::y::r => match binary op x y with
          | some v => next (v::r)
          | none => .unsupported
        | _ => .unsupported

def run (p : Program) (e : Frame) : Nat → Step
  | 0 => fun _ _ _ _ _ => .unsupported
  | n+1 => step p e (run p e n)

def body (p : Program) (e : Frame) (s m : Store) (guard pc fuel : Nat) :=
  run p e fuel ((Dispatch.fetch p.blocks guard).drop (pc-guard)) [e.d.sig] m s []

end AMM
