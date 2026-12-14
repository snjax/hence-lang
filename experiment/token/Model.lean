import token.Raw
namespace Fixed
open ERC20
set_option maxHeartbeats 4000000

inductive Slot
  | balance (a : Nat)
  | allowance (o s : Nat)
  deriving DecidableEq

abbrev Book := Slot → Nat
def bal (b : Book) (a : Nat) := b (.balance a)
def allow (b : Book) (o s : Nat) := b (.allowance o s)
def balances (b : Book) : Balances := fun a => bal b a.owner
def allowances (b : Book) : Allowances := fun o s => allow b o.owner s.owner
def key (h : Hash) : Slot → Nat
  | .balance i => B h i
  | .allowance o s => A h o s

-- Fix a finite superset of the accounts in a trace. No claim that a
-- 256-bit hash injects the universe of all pairs of 160-bit addresses.
def used (u : List Nat) : Slot → Prop
  | .balance i => i ∈ u
  | .allowance o s => o ∈ u ∧ s ∈ u

def Separated (h : Hash) (u : List Nat) :=
  ∀ i j, used u i → used u j → key h i = key h j → i = j

def Represents (h : Hash) (u : List Nat) (st : Store) (b : Book) :=
  ∀ i, used u i → st (key h i) = b i

def mass (u : List Nat) (b : Book) := (u.map (bal b)).sum

structure Well (u : List Nat) (b : Book) : Prop where
  total : mass u b = supply
  zeroBal : bal b 0 = 0
  bound : ∀ o s, allow b o s ≤ unlimited
  zeroAllow : ∀ o s, o = 0 ∨ s = 0 → allow b o s = 0
  outside : ∀ i, ¬used u i → b i = 0

abbrev Writes := List (Slot × Nat)
def commit {α : Type} [DecidableEq α] (k : Slot → α) (st : α → Nat) (xs : Writes) :=
  xs.foldl (fun s (q,v) => put s (k q) v) st

inductive Reply
  | ok (data : Bytes) (logs : List Log) (writes : Writes)
  | revert (data : Bytes)
  | forbidden

def Reply.changes : Reply → Writes
  | .ok _ _ w => w
  | _ => []

def Reply.next (b : Book) (r : Reply) := commit id b r.changes

def realize (h : Hash) (st : Store) : Reply → Out
  | .ok d l w => .ok d l (commit (key h) st w)
  | .revert d => .revert d
  | .forbidden => .forbidden

inductive Request
  | invalid | name | symbol | decimals | totalSupply
  | balanceOf (i : Nat)
  | allowance (o s : Nat)
  | approve (s n : Nat)
  | transfer (d n : Nat)
  | transferFrom (s d n : Nat)

def parse (d : Dispatch.Input) : Nat → Request
  | 0x06fdde03 => .name
  | 0x95d89b41 => .symbol
  | 0x313ce567 => .decimals
  | 0x18160ddd => .totalSupply
  | 0x70a08231 => .balanceOf (d.load 4)
  | 0xdd62ed3e => .allowance (d.load 4) (d.load 36)
  | 0x095ea7b3 => .approve (d.load 4) (d.load 36)
  | 0xa9059cbb => .transfer (d.load 4) (d.load 36)
  | 0x23b872dd => .transferFrom (d.load 4) (d.load 36) (d.load 68)
  | _ => .invalid

def lookup (d : Dispatch.Input) := Dispatch.erc20.plan.ms.find? (fun m => d.sig == m.sel)

def decode (d : Dispatch.Input) : Request :=
  match lookup d with
  | none => .invalid
  | some m => if Dispatch.valid d m then parse d m.sel else .invalid

def Covers (u : List Nat) (c : Nat) : Request → Prop
  | .balanceOf i => i ∈ u
  | .allowance o s => o ∈ u ∧ s ∈ u
  | .approve s _ | .transfer s _ => c ∈ u ∧ s ∈ u
  | .transferFrom s d _ => s ∈ u ∧ d ∈ u ∧ c ∈ u
  | _ => True

def deltasOf (b : Book) (s d n : Nat) : Writes :=
  if n = 0 ∨ s = d then []
  else [(.balance s, bal b s - n), (.balance d, bal b d + n)]

-- Error selectors are checked against the imported ABI in token/ABI.lean.
def invalidSender : Nat := 0x96c6fd1e
def invalidReceiver : Nat := 0xec442f05
def invalidApprover : Nat := 0xe602df05
def invalidSpender : Nat := 0x94280d62
def insufficientBalance : Nat := 0xe450d38c
def insufficientAllowance : Nat := 0xfb8f41b2

def payment (e : Env) (b : Book) (s d n : Nat) (debitAllowance : Writes) : Reply :=
  if d = 0 then .revert (bad invalidReceiver)
  else if bal b s < n then .revert (short insufficientBalance s (bal b s) n)
  else if e.static then .forbidden
  else .ok (word 1) (event e.self transferTopic s d n) (debitAllowance ++ deltasOf b s d n)

def spendWrites (b : Book) (s c n : Nat) : Writes :=
  if n = 0 ∨ allow b s c = unlimited then []
  else [(.allowance s c, allow b s c - n)]

def spec (e : Env) (b : Book) : Request → Reply
  | .invalid => .revert []
  | .name => .ok (stringABI "Formal Token") [] []
  | .symbol => .ok (stringABI "FMT") [] []
  | .decimals => .ok (word 18) [] []
  | .totalSupply => .ok (word supply) [] []
  | .balanceOf i => .ok (word (bal b i)) [] []
  | .allowance o s => .ok (word (allow b o s)) [] []
  | .approve s n =>
    if e.caller = 0 then .revert (bad invalidApprover)
    else if s = 0 then .revert (bad invalidSpender)
    else if e.static then .forbidden
    else .ok (word 1) (event e.self approvalTopic e.caller s n) [(.allowance e.caller s,n)]
  | .transfer d n =>
    if e.caller = 0 then .revert (bad invalidSender)
    else payment e b e.caller d n []
  | .transferFrom s d n =>
    let a := allow b s e.caller
    if a < n then .revert (short insufficientAllowance e.caller a n)
    else if s = 0 then .revert (bad invalidApprover)
    else if e.caller = 0 then .revert (bad invalidSpender)
    else if e.static ∧ n ≠ 0 ∧ a ≠ unlimited then .forbidden
    else payment e b s d n (spendWrites b s e.caller n)

end Fixed
