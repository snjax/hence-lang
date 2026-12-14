import FormalEVM.IR.Auto.FrameLink

/-! Wire semantics of fixed-width DSL events for checked action paths.
The DSL supplies argument order, indexing and the signature. The trace must
reproduce the resulting logs exactly, including the original journal. -/
namespace FormalEVM.IR.Auto.FrameProof.Eventful
open EVM DSL.Fixed

def tag (event : Event) := keccak event.canonical.toUTF8.toList

/-- A fixed-size array consumes several ABI words even though it occupies
one signature field. Indexed arrays are outside Fixed.Event.valid. -/
def select (indexed : Bool) : List (Field × Bool) → List Nat → List Nat
  | [], _ => []
  | (field,idx)::fs, vs =>
    let n := field.layout.length
    (if idx = indexed then vs.take n else []) ++ select indexed fs (vs.drop n)

def encodeLog (self : Nat) (l : Log) : Storage.Log :=
  ⟨self, tag l.event :: select true l.event.inputs l.values,
    payload (select false l.event.inputs l.values)⟩

def legal (events : List Event) (l : Log) := l.event.valid && l.valid events

variable {σ : Type}

def Agrees (events : List Event) (encode : σ → List Nat) (d : Endpoint σ) (a : σ)
    (ctx : Context) (i : Input) (s : Storage.State) : LocalPost :=
  fun rev t =>
    let out := d.admit a ctx (Surface.params d.header i)
    if rev then t = s ∧ out = .fail
    else ∃ b logs, out = .done {state := b, logs} ∧ logs.all (legal events) = true ∧
      t.logs = s.logs ++ logs.map (encodeLog ctx.self) ∧ t.current = overlay (encode b) s.current

def Ready (inv : σ → Prop) (encode : σ → List Nat) (a : σ) (s : Storage.State) :=
  Fits encode a s ∧ inv a

def Implements (events : List Event) (inv : σ → Prop) (encode : σ → List Nat)
    (d : Endpoint σ) (tr : FrameProof.Flow) :=
  ImplementsPost (Ready inv encode) (Agrees events encode) d tr

def Linked (events : List Event) (inv : σ → Prop) (c : Bytes) (p : Bucket.Plan)
    (encode : σ → List Nat) (d : Endpoint σ) :=
  LinkedPost c p (Ready inv encode) (Agrees events encode) d

variable {events : List Event} {inv : σ → Prop} {encode : σ → List Nat}
    {d : Endpoint σ} {a : σ} {ctx : Context} {i : Input} {s t : Storage.State}
    {c : Bytes} {p : Bucket.Plan} {hs : List Header} {rows : List FixedEntry.Row}
    {labels : List Nat} {tr : FrameProof.Flow}

theorem committed {b : σ} {logs : List Log}
    (out : d.admit a ctx (Surface.params d.header i) = .done {state := b, logs}) :
    Agrees events encode d a ctx i s false t ↔
      logs.all (legal events) = true ∧ t.logs = s.logs ++ logs.map (encodeLog ctx.self) ∧
      t.current = overlay (encode b) s.current := by
  constructor
  · intro h
    obtain ⟨x,ls,eq,ok⟩ := h
    rw [out] at eq
    cases eq
    exact ok
  · intro h
    exact ⟨b,logs,out,h⟩

theorem reverted : Agrees events encode d a ctx i s true t ↔
    t = s ∧ d.admit a ctx (Surface.params d.header i) = .fail := Iff.rfl

theorem silent {rev : Bool} (h : FrameProof.Agrees encode d a ctx i s rev t) :
    Agrees events encode d a ctx i s rev t := by
  cases rev
  · obtain ⟨b,post,logs,current⟩ := h
    exact ⟨b,[],post,rfl,by simpa using logs,current⟩
  · exact h

theorem link {sigTag : Nat} (ok : FixedEntry.Checked c p hs rows)
    (mem : d.header ∈ hs) (scan : jumpdests c = labels) (sig : FixedEntry.tag d.header = sigTag)
    (code : check c p labels sigTag d.header.size tr = true)
    (model : Implements events inv encode d tr) : Linked events inv c p encode d :=
  linkPost ok mem scan sig code model

end FormalEVM.IR.Auto.FrameProof.Eventful
