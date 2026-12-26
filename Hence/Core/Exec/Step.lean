import Hence.Core.Exec.Code
import Hence.Core.Exec.Space
import Hence.Core.Exec.Signed

/-! One symbolic instruction. `symStep` is total: whatever it cannot model
exactly is `stuck`, which no certificate accepts. -/
namespace Hence.Core.Exec
open EVM World World.Execution
open World.Calls (endOf)

inductive Kind where
  | returned | reverted
  /-- An exceptional halt that no amount of gas avoids. -/
  | fault
  deriving DecidableEq, Repr, Hashable

def Kind.exit (k : Kind) (data : EVM.Bytes) : Exit :=
  match k with
  | .returned => .returned data
  | .reverted => .reverted data
  | .fault => .exception

/-- The only case distinctions of the executor. Both outcomes are explored. -/
inductive Query where
  | test (w : W)
  | readOnly
  deriving Repr

def Query.fact (b : Bool) : Query → Fact
  | .test w => .test w b
  | .readOnly => .readOnly b

inductive Move where
  | go (cost guard : Nat) (s : Sym)
  /-- Case distinction without a machine step. -/
  | ask (q : Query)
  | gas
  | stop (cost : Nat) (kind : Kind) (data : Out)
  /-- An external call. `s` is the state when it has returned. Its latest entry
  of `sent` describes the call. -/
  | call (cost : Nat) (s : Sym)
  /-- The creation of a contract, described in the same way. -/
  | make (cost : Nat) (s : Sym)
  /-- A call of a library. The arguments have to obey the law. The price includes the gas of the library, and
  `guard` is what has to be there so that it gets this gas. -/
  | aid (cost guard : Nat) (law : Law) (args : List W) (s : Sym)
  /-- A call that the machine answers itself. Nobody else runs. -/
  | copy (cost : Nat) (s : Sym)
  | stuck (why : String)
  deriving Repr

def W.num? : W → Option Nat
  | .lit n => some (n % modulus)
  | _ => none

def binOp : Nat → Option (Bin × Nat)
  | 0x01 => some (.add,3)
  | 0x02 => some (.mul,5)
  | 0x03 => some (.sub,3)
  | 0x04 => some (.div,5)
  | 0x06 => some (.mod,5)
  | 0x10 => some (.lt,3)
  | 0x11 => some (.gt,3)
  | 0x12 => some (.slt,3)
  | 0x13 => some (.sgt,3)
  | 0x14 => some (.eq,3)
  | 0x16 => some (.and,3)
  | 0x17 => some (.or,3)
  | 0x18 => some (.xor,3)
  | 0x1a => some (.byte,3)
  | 0x1b => some (.shl,3)
  | 0x1c => some (.shr,3)
  | _ => none

def Sym.sizeOf (s : Sym) : W :=
  match s.ret with
  | none => .lit 0
  | some i => .size (.reply i)

/-- The last call that could move ether, or 0. A static call leaves the contract what it had before. -/
def Sym.purse (s : Sym) : Nat := (s.sent.find? (!·.static)).elim 0 Sent.id

/-- The journal with the ether of the contract. Code without calls keeps the name that it has. -/
def Code.purse (c : Code) (s : Sym) : Nat := if c.outside = none then s.outer else s.purse

/-- Instructions that push a word and read no operand. `e` is the journal with the ether of the contract. -/
def nullary (s : Sym) (e : Nat) : Nat → Option (W × Nat)
  | 0x30 => some (.self,2)
  | 0x33 => some (.caller,2)
  | 0x34 => some (.value,2)
  | 0x36 => some (.size .data,2)
  | 0x38 => some (.size .code,2)
  | 0x3d => some (s.sizeOf,2)
  | 0x42 => some (.time,2)
  | 0x47 => some (.bal e,5)
  | 0x58 => if s.pc < modulus then some (.lit s.pc,2) else none
  | 0x59 => if s.flat ∧ 32*words s.mem.size < modulus then some (.lit (32*words s.mem.size),2) else none
  | 0x5f => some (.lit 0,2)
  | _ => none

def grow (s : Sym) (off n : Nat) : Nat :=
  if n = 0 then 0 else memCost (off+n) - memCost s.mem.size

/-- No chain has larger blocks. An instruction that costs more than this by itself can only fail. -/
def dearest : Nat := 2^32

/-- What is wrong with such code. This is a fault of the code and not something that the engine cannot follow.
A literal length can have 256 bits, so this is tested before anything goes through the words behind it. -/
def tooDear : String := "an instruction that costs more gas than a transaction can have"

/-- What a memory costs that ends behind these bytes, at least. Somebody has paid for all of it, whatever this instruction adds. -/
def W.strain (off : W) (n : Nat) : Nat := if n = 0 then 0 else memCost (off.num?.getD 0 + n)

/-- The most words that a hash or the answer of a call may list. -/
def longest : Nat := 256

def Sym.step (s : Sym) (stack : List W) : Sym := {s with pc := s.pc+1, stack}

/-- Here the code needs a number. If the word has few possible values, each of them is followed. -/
def Sym.pin (s : Sym) (w : W) (why : String) : Move :=
  match w.split s.path variety 32 with
  | some q => .ask (.test q)
  | none => .stuck why

/-- Few questions that turn an address or a length into a number: which case of an `if` it is, or which of two numbers. -/
def Sym.near (s : Sym) (w : W) : Option W :=
  match w.count s.path with
  | some _ => none
  | none => w.split s.path 2 32

/-- `k` bytes of a buffer from a known place. Behind its end there are only zeros. -/
def copied (path : List Fact) (b : Buf) (src : W) (k : Nat) : Option Mem :=
  match src.count path with
  | some o => some (Mem.slice [⟨.buf b,o,k⟩] 0 k)
  | none => match src.seat path with
    | some (some r,_) => if r = .size b then some (Mem.zeros k) else none
    | _ => none

/-- Write `d` for the price `cost` and what the memory costs. -/
def Sym.lay (s : Sym) (cost : Nat) (dst : W) (d : Mem) (rest : List W) : Move :=
  match s.fill dst d with
  | some (t,g) => .go (cost+g) 0 ((s.step rest).laid t)
  | none => s.pin dst "symbolic memory offset"

/-- Copy from a read-only buffer. The length may be unknown. Then the path tells whether it is zero. -/
def symCopy (s : Sym) (b : Buf) (dst src n : W) (rest : List W) : Move :=
  match (s.near dst).or (s.near n) with
  | some q => .ask (.test q)
  | none =>
  match n.count s.path with
  | some k =>
    if k = 0 then .go 3 0 (s.step rest) else
    match copied s.path b src k with
    | some d => s.lay (3+3*words k) dst d rest
    | none =>
    match if k = 32 ∧ b ≠ .code then none else src.split s.path variety 32 with
    | some q => .ask (.test q)
    | none =>
      -- one word from a place that the input names
      if k = 32 then s.lay (3+3*words k) dst [⟨.word (.fetch b src),0,32⟩] rest else .stuck "symbolic copy range"
  | none =>
    if foot s.path (some n) = 0 then .ask (.test n) else
    match dst.seat s.path with
    | some x => match s.space.pour s.path x b src n with
      | some t => .go (3+3*words (peak s.path (some n))+s.space.rise s.path x (peak s.path (some n))) 0 ((s.step rest).laid t)
      | none => s.pin n "symbolic copy range"
    | none => s.pin dst "symbolic copy range"

/-- The answer of this call has less than `n` bytes. -/
def W.shorter (i n : Nat) : W := .mkBin .lt (.size (.reply i)) (.lit n)

/-- RETURNDATACOPY. To read behind the end of the answer is an exceptional halt. -/
def symAnswer (s : Sym) (dst src n : W) (rest : List W) : Move :=
  match s.ret with
  | none => .stuck "a copy of an answer before any call"
  | some i =>
    if src.count s.path = some 0 ∧ n = .size (.reply i) then symCopy s (.reply i) dst src n rest else
    match src.count s.path, n.count s.path with
    | some o, some k =>
      if 2^64 ≤ o+k then .stuck "symbolic copy range" else
      match (W.shorter i (o+k)).decided s.path with
      | some true => .stop 0 .fault (.parts [])
      | some false => symCopy s (.reply i) dst src n rest
      | none => .ask (.test (.shorter i (o+k)))
    | _, _ => .stuck "symbolic copy range"

/-- `k` bytes of the code from `o` on, where every hole of 32 bytes inside is a word of its own. -/
def Code.etch (c : Code) (o k : Nat) : Mem :=
  ((c.holes.filter fun h => h.2 = 32 ∧ o ≤ h.1 ∧ h.1+32 ≤ o+k).map (·.1)).foldr
    (fun h m => m.put (h-o) [⟨.word (.word .code h),0,32⟩]) [⟨.buf .code,o,k⟩]

/-- Whether a word of the code at `w` is a hole for every value that the path allows. -/
def Code.row (c : Code) (path : List Fact) (w : W) : Bool :=
  match w.rowed path with
  | some (a,m,x) => match x.span path with
    | some (o,ks) => ks.all fun k => c.holes.contains (a+m*(o+k),32)
    | none => false
  | none => false

/-- Pieces of the checked code are constants, like those of PUSH. A longer copy stays one piece until somebody reads a word of it. -/
def Code.known (c : Code) (m : Mem) : Mem := m.map fun x => match x.src with
  | .buf .code => if 0 < x.len ∧ x.len ≤ 32 ∧ x.off+x.len ≤ c.bytes.size ∧ c.clear x.off x.len then ⟨.word (.lit (c.fetch x.off x.len)),32-x.len,x.len⟩ else x
  | _ => x

/-- CODECOPY. The bytes of a table are constants, like those of PUSH, and a hole is a word, also if other bytes stand around it.
A hole in a row of them is one word as well, whichever it is. -/
def symCode (c : Code) (s : Sym) (dst src n : W) (rest : List W) : Move :=
  match src.count s.path, n.count s.path with
  | some o, some k =>
    if 0 < k ∧ k ≤ 32 ∧ o+k ≤ c.bytes.size ∧ c.clear o k then s.lay (3+3*words k) dst [⟨.word (.lit (c.fetch o k)),32-k,k⟩] rest
    else if c.holes.any fun h => h.2 = 32 ∧ o ≤ h.1 ∧ h.1+32 ≤ o+k then s.lay (3+3*words k) dst (c.etch o k) rest
    else symCopy s .code dst src n rest
  | none, some 32 =>
    if c.row s.path src then s.lay (3+3*words 32) dst [⟨.word (.fetch .code src),0,32⟩] rest else symCopy s .code dst src n rest
  | _, _ => symCopy s .code dst src n rest

/-- MCOPY. The memory grows over the source as well as over the destination. -/
def symMove (s : Sym) (dst src n : W) (rest : List W) : Move :=
  match ((s.near dst).or (s.near src)).or (s.near n) with
  | some q => .ask (.test q)
  | none =>
  match n.count s.path with
  | some k => match s.view src k with
    | some (d,t,g) => match (s.laid t).fill dst d with
      | some (u,g') => .go (3+3*words k+(g+g')) 0 ((s.step rest).laid u)
      | none => s.pin dst "symbolic copy range"
    | none => s.pin src "symbolic copy range"
  | none => s.pin n "symbolic copy range"

/-- `x*x*…*x` with `n+1` factors. -/
def W.times (x : W) : Nat → W
  | 0 => x
  | n+1 => .mkBin .mul (x.times n) x

/-- EXP. A small power is a product, and a power of two is a shift if the exponent is not too large for that. -/
def symPower (s : Sym) (x y : W) (rest : List W) : Move :=
  match x.known s.path with
  | none => match y.known s.path with
    | some (b+1) => if b < 16 then .go (10+50*byteLength (b+1)) 0 (s.step (x.times b :: rest)) else s.pin x "power of an unknown number"
    | _ => s.pin x "power of an unknown number"
  | some a => match y.known s.path with
    | some b => .go (10+50*byteLength b) 0 (s.step (.lit (power a b) :: rest))
    | none =>
      if 2^a.log2 = a ∧ a.log2*(y.range s.path 8).2 < modulus then
        .go (10+50*byteLength (y.range s.path 8).2) 0 (s.step (.mkBin .shl (.mkBin .mul (.lit a.log2) y) (.lit 1) :: rest))
      else s.pin y "power with an unknown exponent"

def symLog (s : Sym) (count : Nat) (off n : W) (rest : List W) : Move :=
  if rest.length < count then .stuck "log underflow" else
  if .readOnly true ∈ s.path then .stop 0 .fault (.parts []) else
  if .readOnly false ∈ s.path then
    match n.count s.path with
    | some k => match s.view off k with
      | some (d,t,g) =>
        .go (375+375*count+8*k+g) 0
          {(s.step (rest.drop count)).laid t with logs := ⟨rest.take count,d⟩ :: s.logs}
      | none => .stuck "symbolic log range"
    | none => .stuck "symbolic log range"
  else .ask .readOnly

def symStore (s : Sym) (k v : W) (rest : List W) : Move :=
  if .readOnly true ∈ s.path then .stop 0 .fault (.parts []) else
  if .readOnly false ∈ s.path then
    .go ((if k ∈ s.warm then 0 else 2100) + 20000) 2301
      {s.step rest with writes := (k,v) :: s.writes, warm := k :: s.warm}
  else .ask .readOnly

def symHalt (s : Sym) (k : Kind) (off n : W) : Move :=
  match n.count s.path with
  | some m => match s.view off m with
    | some (d,_,g) => if dearest < off.strain m then .stuck tooDear else .stop g k (.parts d)
    | none => .stuck "symbolic return range"
  | none =>
    if foot s.path (some n) = 0 then .ask (.test n) else
    match off.seat s.path with
    | some x => match wholeRoom s.mem x n s.high with
      | some b => .stop 0 k (.whole b)
      | none => .stuck "symbolic return range"
    | none => .stuck "symbolic return range"

def symJump (c : Code) (s : Sym) (cost : Nat) (d : W) (rest : List W) : Move :=
  match d.known s.path with
  | some t => if c.jumps t then .go cost 0 {s with pc := t, stack := rest} else .stuck "jump outside the table"
  | none => s.pin d "symbolic jump target"

/-- The literal in a transient slot, if it is known. -/
def Writes.latest (k : Nat) : Writes → Option Nat
  | [] => none
  | (a,v) :: r => match a.num? with
    | some n => if n = k then v.num? else latest k r
    | none => none

/-- Nothing else was written. -/
def Writes.only (k : Nat) (ws : Writes) : Bool := ws.all fun w => w.1.num? = some k

/-- Every method is closed. Besides its lock the frame keeps nothing in the transient storage. -/
def Outside.shut (o : Outside) (s : Sym) : Bool :=
  match o.guard with
  | some g => s.twrites.only g && match s.twrites.latest g with
    | some v => v != 0 && (o.windows.lookup v).isNone
    | none => false
  | none => false

/-- The frame has not changed the contract, and no call has left methods open: after such a call the writes before it
are not on the list any more. -/
def Sym.still (s : Sym) : Bool := s.writes.isEmpty && s.twrites.isEmpty && s.epoch == 0

/-- Others can read the contract as it was at entry. If it owes ether, then the frame has not paid any either. -/
def Outside.calm (o : Outside) (s : Sym) : Bool :=
  s.still && (!o.owes || s.sent.all fun x => x.during.isEmpty && x.value.num? = some 0)

/-- The methods that a call leaves open. None if the lock closes all of them, or
if the path does not know its value or wrote anything else. Without a lock all are open. But a static call
is harmless as long as the frame has changed nothing, since only views can come back. -/
def Outside.open_ (o : Outside) (static : Bool) (s : Sym) : List String :=
  match o.guard with
  | some g => if s.twrites.only g then match s.twrites.latest g with
      | some v => if v = 0 then [] else (o.windows.lookup v).getD []
      | none => []
    else []
  | none => if (static && o.calm s) || !s.twrites.isEmpty then [] else o.names

/-- Why a call cannot be made here, for the reader. -/
def Outside.ajar (o : Outside) (s : Sym) : String :=
  match s.twrites.find? fun w => o.guard.isNone || w.1.num? ≠ o.guard with
  | some w => s!"a call after a write to transient storage {(w.1.num?.map toString).getD "at a computed place"} that is not the lock"
  | none => if s.still && !o.calm s then "a call after a payment while other methods are open" else
    "a call while other methods are open"

/-- The output range after call `id`, word by word. A short answer leaves the
rest of the range as it was. -/
def heard (id words : Nat) : Mem :=
  (List.range words).map fun i => ⟨.word (.ite (.mkBin .lt (.size (.reply id)) (.lit (32*(i+1))))
    (.word (.reply (id+1)) (32*i)) (.word (.reply id) (32*i))),0,32⟩

/-- The memory of a call that sends `n` bytes from `i` and writes `d` at `out`: what it sends, what stands there afterwards, and what
this adds to its price. After a call the memory ends with a whole word. At computed places nobody knows with which one. -/
def Sym.span (s : Sym) (i : W) (n : Nat) (out : W) (d : Mem) : Option (Mem × Space × Nat) :=
  match s.flat, i.num?, out.num? with
  | true, some i, some o =>
    let size := 32 * words (max s.mem.size (max (endOf i n) (endOf o d.size)))
    let mem := s.mem.slice 0 size
    some (mem.slice i n,{mem := mem.put o d},memCost size - memCost s.mem.size)
  | _, _, _ => match s.view i n with
    | some (sent,t,g) => ((s.laid {t with loose := true}).fill out d).map fun (u,g') => (sent,u,g+g')
    | none => none

/-- The arguments of the method, if this is its input. -/
def Help.args (h : Help) (m : Mem) : Option (List W) :=
  match m.slice 0 4 with
  | [⟨.word w,off,4⟩] =>
    if off ≤ 28 ∧ w.num?.any (· / 256^(28-off) % 256^4 = h.selector) then (List.range h.inputs).mapM fun i => (m.slice (4+32*i) 32).toWord else none
  | _ => none

/-- The words of the answer number `id`, from which the fact about it speaks. -/
def Help.words (h : Help) (id : Nat) (args : List W) : List W :=
  .var id :: .size (.reply id) :: ((List.range h.outputs).map fun i => .word (.reply id) (32*i)) ++ args

def strangeAddress : String := "a library is asked at another address"
def strangeMethod : String := "a library is asked for another method"
def strangeLength : String := "a library is asked with input or output of another length"

/-- STATICCALL of a library. It has no state and calls nobody, so nothing changes but the memory and what
is warm. Like any other call it is only made in a phase. -/
def symAid (o : Outside) (h : Help) (s : Sym) (static : Bool) (gas target i n out m : W) (rest : List W) : Move :=
  if s.fuel.map W.var ≠ some gas then .stuck "a call has to pass on all gas" else
  if static = false then .stuck "a library is asked by CALL" else
  if h.outputs = 0 then .stuck "a library is asked for nothing" else
  if target.num? ≠ some h.address then .stuck strangeAddress else
  if !(o.shut s || o.calm s) then .stuck "a library is asked while other methods are open" else
  match n.count s.path, m.count s.path with
  | some n, some m =>
    if n ≠ 4+32*h.inputs ∨ m ≠ 32*h.outputs ∨ 2^64 ≤ n ∨ longest < h.outputs then .stuck strangeLength else
    if dearest < max (i.strain n) (out.strain m) then .stuck tooDear else
    match s.span i n out (heard s.vars h.outputs) with
    | none => .stuck "symbolic range of a call"
    | some (sent,t,g) =>
    match h.args sent with
    | none => .stuck strangeMethod
    | some args =>
      let id := s.vars
      let own := g + 2600
      .aid (own+h.gas) (own+h.gas+h.gas/63+1) h.law args
        {(s.step (.var id :: rest)).laid t with
          ret := some id, vars := id+2, fuel := none, aids := id :: s.aids
          path := .law h.fact (h.words id args) :: .test (.bin .lt (.var id) (.lit 2)) true :: s.path}
  | _, _ => .stuck "symbolic range of a call"

/-- The value of a call is shown to be zero on this path. -/
def W.vanishes (path : List Fact) (value : W) : Bool := value.cond.1.decided path = some !value.cond.2

/-- Ether never leaves a static frame. A frame that has not written anything yet may be one, so this asks. If it is static, the
call ends it, unless the value is zero. -/
def symEther (s : Sym) (value : W) (call : Move) : Move :=
  if value.num? = some 0 || .readOnly false ∈ s.path || value.vanishes s.path then call else
  if .readOnly true ∈ s.path then
    if value.cond.1.decided s.path = some value.cond.2 then .stop 0 .fault (.parts []) else .ask (.test value.cond.1)
  else .ask .readOnly

/-- The most bytes that a call of address 4 may copy. If less than their price of 126 gas is left for it, then at most 1 stays
behind, and the next instruction fails, see `Code.weighs`. -/
def echoed : Nat := 1184

/-- A call of address 4 gives back what it is sent. The machine does this itself, and code for older machines copies its memory
so. Many do not look at the flag. -/
def symEcho (s : Sym) (gas i n out m : W) (rest : List W) : Move :=
  if s.fuel.map W.var ≠ some gas then .stuck "a call has to pass on all gas" else
  match n.count s.path, m.count s.path with
  | some n, some m =>
    if echoed < n ∨ n < m then .stuck s!"a copy by a call that asks for {m} bytes and sends {n}, or for more than {echoed}" else
    if dearest < max (i.strain n) (out.strain m) then .stuck tooDear else
    match s.span i n out [] with
    | none => .stuck "symbolic range of a copy by a call"
    | some (sent,_,_) =>
    match s.span i n out (sent.slice 0 m) with
    | none => .stuck "symbolic range of a copy by a call"
    | some (_,t,g) =>
    .copy (g + 2600 + (15+3*words n))
      {(s.step (.lit 1 :: rest)).laid t with ret := some s.vars, vars := s.vars+2, fuel := none}
  | _, _ => .stuck "symbolic range of a copy by a call"

/-- The gas of a CALL: `some none` if it passes on all, `some (some c)` if it names at most `c`. Less than all is only
taken for a payment without calldata, and only up to an amount that a send of the specification names. solc writes `2300 * iszero(value)` for `transfer`, so `c` is an upper bound and not a constant. -/
def Outside.named (o : Outside) (s : Sym) (static : Bool) (gas n : W) : Option (Option Nat) :=
  if s.fuel.map W.var = some gas then some none else
  let c := (gas.range s.path 8).2
  if n.num? = some 0 ∧ static = false ∧ o.caps.any (c ≤ ·) then some (some c) else none

/-- The length of the code that answered last, if it is that of `a`. -/
def Sym.answerer (s : Sym) (a : W) : Option Nat :=
  match s.sent with
  | x :: _ => if x.target = a ∧ x.made = none then some (x.id+1) else none
  | [] => none

/-- The path knows that there is code at the address. -/
def Sym.manned (s : Sym) (a : W) : Bool :=
  (W.codeSize s.outer a).decided s.path = some true ||
    match s.answerer a with
    | some i => (W.var i).decided s.path = some true
    | none => false

/-- Code never goes away, so the target of the call `id` still has some afterwards. Old compilers look for the code only
before the call. -/
def Sym.manning (s : Sym) (a : W) (id : Nat) : List Fact := if s.manned a then [.test (.var (id+1)) true] else []

/-- CALL, or STATICCALL with the value zero. A static call is harmless as long
as the frame has changed nothing: only views can come back. If methods stay open,
storage is unknown afterwards, and the writes so far belong to the time before. -/
def symCall (o : Outside) (s : Sym) (static : Bool) (gas target value i n out m : W) (rest : List W) : Move :=
  if let some h := o.help s.pc then symAid o h s static gas target i n out m rest else
  if target.num? = some 4 ∧ (static = true ∨ value.num? = some 0) then symEcho s gas i n out m rest else
  match o.named s static gas n with
  | none => .stuck "a call has to pass on all gas"
  | some named =>
  if !(o.shut s || (static && o.calm s) || !(o.open_ static s).isEmpty) then .stuck (o.ajar s) else
  if !(static || value.num? = some 0 || .readOnly false ∈ s.path || value.vanishes s.path) then .stuck "ether from a static call" else
  match n.count s.path, m.count s.path with
  | some n, some m =>
    if m % 32 ≠ 0 then .stuck "part of a word as the output of a call" else
    if dearest < max (i.strain n) (out.strain m) then .stuck tooDear else
    if longest < m/32 then .stuck "a call with an output of more than 8192 bytes" else
    match s.span i n out (heard s.vars (m/32)) with
    | none => .stuck "symbolic range of a call"
    | some (data,t,g) =>
    let id := s.vars
    -- with 2600 more for an account that delegates, see `Placed.price`
    .call (g + 2600 + (if static || value.num? = some 0 then 0 else 34000) +
        if static || value.num? = some 0 then 2600 else 0)
      {(s.step (.var id :: rest)).laid t with
        ret := some id, outer := id, vars := id+2, logs := [], fuel := none
        epoch := if (o.open_ static s).isEmpty then s.epoch else id
        writes := if (o.open_ static s).isEmpty then s.writes else []
        sent := ⟨id,static,target,if static then .lit 0 else value,data,s.logs,o.open_ static s,none,named⟩ :: s.sent
        path := .test (.bin .lt (.var id) (.lit 2)) true :: (s.manning target id ++ s.path)}
  | _, _ => .stuck "symbolic range of a call"

/-- The bytes, if the input has no say in them: numbers and pieces of the code without holes. -/
def Chunk.spell (code : Code) (c : Chunk) : Option EVM.Bytes :=
  match c.src with
  | .word (.lit n) => some (slice (write 32 (n % modulus)) c.off c.len)
  | .buf .code => if c.off+c.len ≤ code.bytes.size ∧ code.clear c.off c.len = true then some (code.bytes.extract c.off (c.off+c.len)).toList else none
  | .zero => some (List.replicate c.len 0)
  | _ => none

def Mem.spell (code : Code) : Mem → Option EVM.Bytes
  | [] => some []
  | c :: m => match c.spell code, spell code m with
    | some a, some b => some (a++b)
    | _, _ => none

theorem slice_known {code : Code} {image : EVM.Bytes} (at_ : ∀ {i : Nat} {b : UInt8}, code.byte i = some b → image[i]? = some b)
    {off n : Nat} (fit : off+n ≤ code.bytes.size) (free : code.clear off n = true) :
    slice image off n = (code.bytes.extract off (off+n)).toList := by
  refine slice_ext (slice_length _ _ _) (by rw [Array.length_toList,Array.size_extract]; omega) fun i lt => ?_
  have here : code.bytes[off+i]? = some (code.bytes[off+i]'(by omega)) := Array.getElem?_eq_getElem (by omega)
  rw [slice_get,ite_eq_left lt,at_ ((Code.byte_clear free lt).trans here),Array.getElem?_toList,Array.getElem?_extract,ite_eq_left (by omega),here]
  rfl

theorem Mem.spell_den [Hash] {ρ : Val} {code : Code} (at_ : ∀ {i : Nat} {b : UInt8}, code.byte i = some b → (ρ.buf .code)[i]? = some b)
    {m : Mem} {bs : EVM.Bytes} (h : m.spell code = some bs) : m.den ρ = bs := by
  induction m generalizing bs with
  | nil => cases h; rfl
  | cons c m ih =>
    unfold spell at h
    split at h
    · next a b ha hb =>
      cases h
      change c.den ρ ++ Mem.den ρ m = _
      rw [ih hb]
      congr 1
      unfold Chunk.spell at ha
      unfold Chunk.den
      split at ha
      · next n e => cases ha; rw [e,Src.den,W.den]
      · next e =>
        split at ha
        · next fit => cases ha; rw [e]; exact slice_known at_ fit.1 fit.2
        · contradiction
      · next e => cases ha; rw [e]; exact slice_nil _ _
      · contradiction
    · contradiction

/-- The child whose initcode stands at the start of `m`, and the length of this code. -/
def Code.kid (c : Code) (kids : List (String × EVM.Bytes)) (m : Mem) : Option (String × Nat) :=
  kids.findSome? fun (name,init) =>
    if init.length ≤ m.size ∧ (m.slice 0 init.length).spell c = some init ∧ kids.lookup name = some init
    then some (name,init.length) else none

/-- What is wrong when the code creates a contract that nobody verified. This is a fault of the code and
not something that the engine cannot follow. -/
def strangeChild : String := "a creation from initcode that is not one of a known contract"

/-- These stop the engine as well, but the code is at fault: it does something else than the package says. -/
def mistakes : List String := [strangeChild,strangeAddress,strangeMethod,strangeLength]

/-- CREATE of a contract whose initcode is a part of this one. Its constructor
calls nobody, so the lock does not matter. -/
def symMake (c : Code) (o : Outside) (s : Sym) (value i n : W) (rest : List W) : Move :=
  if .readOnly true ∈ s.path then .stuck "a creation in a static call" else
  if !s.flat then .stuck "a creation with memory at computed places" else
  if .readOnly false ∈ s.path then
    match i.num?, n.num? with
    | some i, some n =>
      if 49152 < n then .stuck "initcode that is too long" else
      match c.kid o.kids (s.mem.slice i n) with
      | some (name,k) =>
        let id := s.vars
        .make (32000 + grow s i n + 2 * words n)
          {s.step (.var id :: rest) with
            mem := s.mem.extend i n
            ret := some id, outer := id, vars := id+2, logs := [], fuel := none
            sent := ⟨id,false,.lit 0,value,(s.mem.slice i n).drop k,s.logs,[],some name,none⟩ :: s.sent
            path := .test (.bin .lt (.var id) (.lit (2^160))) true :: s.path}
      | none => .stuck strangeChild
    | _, _ => .stuck "symbolic range of initcode"
  else .ask .readOnly

/-- Lean cannot split a match with many more cases than `symSpecial` has. -/
def symRare (c : Code) (s : Sym) : Nat → List W → Move
  | 0x31, a :: r => if a = .self then .go 2600 0 (s.step (.bal (c.purse s) :: r)) else .stuck "the ether of another account"
  | 0x3e, dst :: src :: n :: r => symAnswer s dst src n r
  | _, _ => .stuck "unsupported instruction or short stack"

/-- Instructions with a fixed operand shape other than the binary ones. -/
def symSpecial (c : Code) (s : Sym) : Nat → List W → Move
  | 0x00, _ => .stop 0 .returned (.parts [])
  | 0x05, a :: b :: r => .go 5 0 (s.step (a.sdiv b :: r))
  | 0x07, a :: b :: r => .go 5 0 (s.step (a.smod b :: r))
  | 0x08, a :: b :: m :: r => .go 8 0 (s.step (a.addmod b m :: r))
  | 0x09, a :: b :: m :: r => .go 8 0 (s.step (.mulmod a b m :: r))
  | 0x0a, a :: b :: r => symPower s a b r
  | 0x0b, k :: a :: r =>
    match k.known s.path with
    | some k => .go 5 0 (s.step (a.extend k :: r))
    | none => s.pin k "sign extension of an unknown length"
  | 0x15, a :: r => .go 3 0 (s.step (.mkUn .iszero a :: r))
  | 0x19, a :: r => .go 3 0 (s.step (.mkUn .not a :: r))
  | 0x1d, k :: a :: r => .go 3 0 (s.step (k.sar a :: r))
  | 0x20, off :: n :: r =>
    match n.count s.path with
    | some k => match s.view off k with
      | some (d,t,g) =>
        if dearest < off.strain k then .stuck tooDear else
        if longest < k/32 then .stuck "a hash of more than 8192 bytes" else
        match Mem.toArgs (k/32) d with
        | some args => .go (30+6*words k+g) 0 {(s.step (.hash args :: r)).laid t with asks := args :: s.asks}
        | none => .stuck "hash of partial words or of too many"
      | none => .stuck "symbolic hash range"
    | none => .stuck "symbolic hash range"
  | 0x35, off :: r =>
    match off.num? with
    | some o => .go 3 0 (s.step (.word .data o :: r))
    | none => .go 3 0 (s.step (.fetch .data off :: r))
  | 0x37, dst :: src :: n :: r => symCopy s .data dst src n r
  | 0x39, dst :: src :: n :: r => symCode c s dst src n r
  | 0x3b, a :: r => match s.answerer a with
    | some i => .go 100 0 (s.step (.var i :: r))
    | none => match c.outside with
      | some _ => .go 2600 0 (s.step (.codeSize s.outer a :: r))
      | none => .stuck "code of an unknown address"
  | 0x50, _ :: r => .go 2 0 (s.step r)
  | 0x51, off :: r =>
    match s.near off with
    | some q => .ask (.test q)
    | none => match s.view off 32 with
      | some (d,t,g) =>
        match (c.known d).toWord with
        | some w => .go (3+g) 0 ((s.step (w :: r)).laid t)
        | none => .stuck "load of a partial word"
      | none => s.pin off "symbolic memory offset"
  | 0x52, off :: v :: r =>
    match s.near off with
    | some q => .ask (.test q)
    | none => s.lay 3 off [⟨.word v,0,32⟩] r
  | 0x53, off :: v :: r =>
    match s.near off with
    | some q => .ask (.test q)
    | none => s.lay 3 off [⟨.word v,31,1⟩] r
  | 0x54, k :: r =>
    .go (if k ∈ s.warm then 100 else 2100) 0
      {s.step (s.writes.load s.path (fun k => (W.sel s.epoch k).settled s.path) k :: r) with warm := k :: s.warm}
  | 0x55, k :: v :: r => symStore s k v r
  | 0x56, d :: r => symJump c s 8 d r
  | 0x57, d :: w :: r =>
    match w.num? with
    | some 0 => .go 10 0 (s.step r)
    | some _ => symJump c s 10 d r
    | none =>
      match w.cond.1.decided s.path with
      | some b => if b = w.cond.2 then symJump c s 10 d r else .go 10 0 (s.step r)
      | none => .ask (.test w.cond.1)
  | 0x5a, _ => .gas
  | 0x5b, r => .go 1 0 (s.step r)
  | 0x5c, k :: r => .go 100 0 (s.step (s.twrites.load s.path (.tsel s.epoch) k :: r))
  | 0x5d, k :: v :: r =>
    if .readOnly true ∈ s.path then .stop 0 .fault (.parts []) else
    if .readOnly false ∈ s.path then
      .go 100 0 {s.step r with twrites := (k,v) :: s.twrites}
    else .ask .readOnly
  | 0x5e, dst :: src :: n :: r => symMove s dst src n r
  | 0xf0, v :: i :: n :: r =>
    match c.outside with
    | some o => symMake c o s v i n r
    | none => .stuck "creation"
  | 0xf1, g :: a :: v :: i :: n :: out :: m :: r =>
    match c.outside with
    | some o => symEther s v (symCall o s false g a v i n out m r)
    | none => .stuck "external call"
  | 0xfa, g :: a :: i :: n :: out :: m :: r =>
    match c.outside with
    | some o => symCall o s true g a (.lit 0) i n out m r
    | none => .stuck "external call"
  | 0xf3, off :: n :: _ => symHalt s .returned off n
  | 0xfd, off :: n :: _ => symHalt s .reverted off n
  | 0xfe, _ => .stop 0 .fault (.parts [])
  | n, st => symRare c s n st

/-- What a PUSH of `w` bytes puts on the stack. Bytes that the constructor filled in stay a part of a word of the code. -/
def Code.pushed (c : Code) (k w : Nat) : W := if c.clear k w then .lit (c.fetch k w) else W.cut (.word .code k) 0 w

def symStep (c : Code) (s : Sym) : Move :=
  match c.byte s.pc with
  | none => .stuck "execution leaves the checked code"
  | some b =>
    let op := b.toNat
    if let some (o,g) := binOp op then
      match s.stack with
      | x :: y :: r => .go g 0 (s.step (.mkBin o x y :: r))
      | _ => .stuck "short stack"
    else if op = 0x38 ∧ c.whole = true ∧ c.bytes.size < modulus then .go 2 0 (s.step (.lit c.bytes.size :: s.stack))
    else if let some (w,g) := nullary s (c.purse s) op then .go g 0 (s.step (w :: s.stack))
    else if 0x60 ≤ op ∧ op ≤ 0x7f then
      let w := op-0x5f
      if s.pc+1+w ≤ c.bytes.size then
        .go 3 0 {s with pc := s.pc+1+w, stack := c.pushed (s.pc+1) w :: s.stack}
      else .stuck "truncated push"
    else if 0x80 ≤ op ∧ op ≤ 0x8f then
      match s.stack[op-0x80]? with
      | some x => .go 3 0 (s.step (x :: s.stack))
      | none => .stuck "short stack"
    else if 0x90 ≤ op ∧ op ≤ 0x9f then
      match s.stack, s.stack[op-0x8f]? with
      | x :: _, some y => .go 3 0 (s.step ((s.stack.set 0 y).set (op-0x8f) x))
      | _, _ => .stuck "short stack"
    else if 0xa0 ≤ op ∧ op ≤ 0xa4 then
      match s.stack with
      | off :: n :: rest => symLog s (op-0xa0) off n rest
      | _ => .stuck "short stack"
    else symSpecial c s op s.stack

end Hence.Core.Exec
