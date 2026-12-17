import FormalEVM.IR.Auto.Batch.ProjectReplay
import FormalEVM.IR.Auto.Remote.Sequence.Core

/-! Replay both the EVM and the Fixed source on every client invocation. The
source consumes only the child exits, checking the requested ABI, mode, target
and arguments itself. Compare the client's committed scalar fields and any
chosen indexed cells after creation, other calls, successes and rollbacks. -/
namespace FormalEVM.IR.Auto.Batch.ProjectReplay
open World World.Execution DSL.Fixed FrameProof

structure Model (σ : Type) where
  ctor : Constructor σ
  methods : List (Endpoint σ)
  slots : σ → List Nat
  cells : σ → List (Nat × Nat) := fun _ => []

variable {σ : Type}

/-- A binary table is keyed by the actual source ABI. For the address book
observe all participants and address-sized argument words, including those
in denied or reverted calls. This finite check complements the representation
theorems, which use a symbolic address tail of length 2^160. -/
def withTables (m : Model σ) (balance : σ → Nat → Nat) (pairs : σ → Nat → Nat → Nat)
    (rd wr : List Nat) (txs : List Transaction) : Model σ :=
  let calls := requests txs 0
  let addrs := ((txs.flatMap fun t => [t.sender.val,t.target.val]) ++
    calls.flatMap fun q => (decode ((q.data.length - 4) / 32) (q.data.drop 4)).filter (· < 2^160)
    ).eraseDups
  let keys := (PairScope.collect m.methods rd wr (calls.map PairScope.probe)).eraseDups
  let digests := keys.map fun k => (LP.limit k.1 k.2,k)
  {m with cells := fun s =>
    (addrs.map fun a => ((m.slots s).length + a,balance s a)) ++
    digests.map fun (h,k) => (h,pairs s k.1 k.2)}

/-- Consume exactly the observations that occurred. Only a caller with
    independent evidence of exhaustion may stop at an unfinished request. -/
def consume (caller : Address) (flow : Flow (Result σ)) :
    List Child → Except String (Flow (Result σ))
  | [] => .ok flow
  | c :: cs => do
    let .call req k := flow | throw "extra child"
    if c.sender != caller || c.target.val != req.target || c.input != Remote.calldata req ||
        c.kind != (if req.method.view then .staticCall else .call 0) then
      throw "DSL child differs"
    let reply := if req.method.view then Remote.decode c.result else Remote.Token.decode c.result
    consume caller (k reply) cs

def context (t : Transaction) : Context := ⟨t.sender.val,t.target.val,t.now.val⟩

def dispatch (routes : List (Nat × Endpoint σ)) (s : σ) (t : Transaction) : Flow (Result σ) :=
  let tag := EVM.read 4 t.input
  match routes.filter (·.1 == tag) with
  | [(_, d)] =>
    if t.input.length < d.header.size then .fail
    else d.admit s (context t) (decode d.header.layout.length (t.input.drop 4))
  | _ => .fail

def stepModel (routes : List (Nat × Endpoint σ)) (s : σ) (t : Transaction) :
    Except String σ := do
  let out ← consume t.target (dispatch routes s t) t.children
  match out with
  | .fail | .reason _ =>
    let reason := match out with
      | .reason m => Remote.Sequence.reasonData m
      | _ => []
    if t.result != .reverted reason || !t.logs.isEmpty then throw "DSL revert differs"
    return s
  | .done r =>
    if t.result != .returned (encode r.values) then throw "DSL output differs"
    let own := t.logs.filter (·.address == t.target.val)
    if own != r.logs.map (Eventful.encodeLog t.target.val) then throw "DSL events differ"
    return r.state
  | .call .. => throw "missing DSL child"

def checkStorage (m : Model σ) (s : σ) (read : Nat → Nat) : Except String Unit := do
  for (v, i) in (m.slots s).zipIdx do
    if read i != v then throw s!"DSL scalar slot {i} differs"
  for (k, v) in m.cells s do
    if read k != v then throw s!"DSL indexed slot {k} differs"

/-- A provider may query deployed client views from a direct call. The machine
has already matched these children against the receipt. Only isolated views,
with no changes to the observed client state, are admitted here. -/
def checkViews (routes : List (Nat × Endpoint σ)) (m : Model σ) (a : Address) (s : σ)
    (t : Transaction) : Except String Unit := do
  for c in t.children do
    if c.target == a then
      if c.sender != t.target || c.kind != .staticCall then throw "expected static view"
      let [(_,d)] := routes.filter (·.1 == EVM.read 4 c.input) | throw "unknown nested selector"
      if !d.header.view || c.input.length < d.header.size then throw "invalid nested view"
      let next ← stepModel routes s {t with
        target := a, sender := c.sender, input := c.input
        result := c.result, children := [], logs := []}
      if m.slots next != m.slots s || m.cells next != m.cells s then
        throw "nested view changes client state"

/-- Rejection is explicit for any transaction on which the DSL cannot be
replayed. In particular an underfunded EVM call cannot satisfy a successful
source transition. Peers use their ordinary bytecode certificates. -/
def monitor {α β : Type} (runner : Runner α)
    (initial : β) (visit : Transaction → State → Option α → β → Except String β)
    (checkFinal : β → Option String) (images : Images) (m : Model σ) (txs : List Transaction)
    (views : Bool := false) : Option (Nat × String) := Id.run do
  let routes := m.methods.map fun d => (EVM.methodID d.header.canonical, d)
  let mut j : State := {ledger := {state := {}}}
  let mut books := initial
  let mut client : Option (Address × σ) := none
  for (t, i) in txs.zipIdx 1 do
    match checkUsing runner images j t with
    | .error msg => return some (i,msg)
    | .ok (next,trace) =>
      j := next
      match visit t j trace books with
      | .error msg => return some (i,msg)
      | .ok b => books := b
    if t.deploy == some 0 then
      if client.isSome then return some (i,"duplicate client")
      let args := decode (m.ctor.inputs.flatMap Field.layout).length t.input
      let .done s := m.ctor.init (context t) args | return some (i,"DSL constructor failed")
      client := some (t.target,s)
    else if let some (a,s) := client then
      if t.target == a then
        match stepModel routes s t with
        | .error msg => return some (i,msg)
        | .ok r => client := some (a,r)
      else if views then
        if let .error msg := checkViews routes m a s t then return some (i,msg)
    if let some (a,s) := client then
      if let .error msg := checkStorage m s (j.ledger.state.current a) then
        return some (i,msg)
  if client.isNone then return some (0,"missing client")
  return (checkFinal books).map fun msg => (txs.length,msg)

def firstDivergence (images : Images) (m : Model σ) (txs : List Transaction) :
    Option (Nat × String) :=
  monitor ordinary () (fun _ _ _ _ => .ok ()) (fun _ => none) images m txs

end FormalEVM.IR.Auto.Batch.ProjectReplay
