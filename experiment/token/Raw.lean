import token.VM

namespace Fixed
open Dispatch (flag M)
set_option maxHeartbeats 20000000
set_option maxRecDepth 32000

def transferTopic : Nat := 0xddf252ad1be2c89b69c2b068fc378daa952ba7f163c4a11628f55a4df523b3ef
def approvalTopic : Nat := 0x8c5be1e5ebec7d5bd14f71427d1e84f3dd0314c0f7b2291e5b200ac8c7c3b925
def event (self t s d n : Nat) : List Log := [⟨self,[t,s,d],word n⟩]
def bad (sig : Nat) := selector sig ++ word 0
def short (sig who haveN need : Nat) := selector sig ++ word who ++ word haveN ++ word need

def B (h : Hash) (s : Nat) := h s 0
def A (h : Hash) (o c : Nat) := h c (h o 1)

theorem deploy_raw (h : Hash) (self sender value : Nat) :
    deploy h self sender value =
      if flag (sender = 0) = 0 then
        .ok ((creation.drop 101).take 999) (event self transferTopic 0 sender ERC20.supply)
          (put (fun _ => 0) (B h sender) ERC20.supply)
      else .revert (bad 0xec442f05) := by rfl

theorem allowance_raw (e : Env) (st : Store) (r : Nat) :
    body e st 343 [r] = .ok (word (st (A e.hash (e.input.load 4) (e.input.load 36)))) [] st := by rfl

theorem balance_raw (e : Env) (st : Store) (r : Nat) :
    body e st 401 [r] = .ok (word (st (B e.hash (e.input.load 4)))) [] st := by rfl

theorem decimals_raw (e : Env) (st : Store) (r : Nat) :
    body e st 293 [r] = .ok (word 18) [] st := by rfl

theorem supply_raw (e : Env) (st : Store) (r : Nat) :
    body e st 309 [r] = .ok (word ERC20.supply) [] st := by rfl

def stringABI (s : String) := word 32 ++ word s.utf8ByteSize ++
  (s.toUTF8.data.toList.map UInt8.toNat ++ List.replicate (32-s.utf8ByteSize) 0)

theorem name_raw (e : Env) (st : Store) (r : Nat) :
    body e st 249 [r] = .ok (stringABI "Formal Token") [] st := by rfl

theorem symbol_raw (e : Env) (st : Store) (r : Nat) :
    body e st 214 [r] = .ok (stringABI "FMT") [] st := by rfl

theorem approve_raw (e : Env) (st : Store) (r : Nat) :
    body e st 440 [r] =
      let c := e.caller
      let s := e.input.load 4
      let n := e.input.load 36
      if flag (c = 0) = 0 then
        if flag (s = 0) = 0 then
          if e.static then .forbidden else if e.static then .forbidden else
            .ok (word 1) (event e.self approvalTopic c s n) (put st (A e.hash c s) n)
        else .revert (bad 0x94280d62)
      else .revert (bad 0xe602df05) := by rfl

def emitMove (e : Env) (s d n : Nat) (st : Store) : Out :=
  if e.static then .forbidden else .ok (word 1) (event e.self transferTopic s d n) st

def sub256 (a n : Nat) := (a+M-n)%M

-- Symbolic result of the common transfer suffix. Both callers are reduced
-- from their entry bytes to the final outputs, without a control-flow cut.
def movement (e : Env) (st : Store) (s d n : Nat) : Out :=
  let a := B e.hash s
  let b := B e.hash d
  if flag (d = 0) = 0 then
    if n = 0 then emitMove e s d n st
    else if flag (st a < n) = 0 then
      if s ^^^ d = 0 then emitMove e s d n st
      else if e.static then .forbidden else
        let u := put st a (sub256 (st a) n)
        if e.static then .forbidden else emitMove e s d n (put u b ((u b + n)%M))
    else .revert (short 0xe450d38c s (st a) n)
  else .revert (bad 0xec442f05)

theorem transfer_raw (e : Env) (st : Store) (r : Nat) :
    body e st 694 [r] =
      if flag (e.caller = 0) = 0 then
        movement e st e.caller (e.input.load 4) (e.input.load 36)
      else .revert (bad 0x96c6fd1e) := by rfl

theorem from_raw (e : Env) (st : Store) (r : Nat) :
    body e st 572 [r] =
      let s := e.input.load 4
      let d := e.input.load 36
      let n := e.input.load 68
      let c := e.caller
      let a := A e.hash s c
      if flag (n = 0) = 0 then
        if flag (st a < n) = 0 then
          if M-1-st a = 0 then movement e st s d n
          else if e.static then .forbidden
          else movement e (put st a (sub256 (st a) n)) s d n
        else .revert (short 0xfb8f41b2 c (st a) n)
      else if flag (s = 0) = 0 then
        if c = 0 then .revert (bad 0x94280d62)
        else movement e st s d n
      else .revert (bad 0xe602df05) := by rfl

end Fixed
