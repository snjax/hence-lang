import FormalEVM.DSL.Service.Semantics

namespace FormalEVM.DSL.Service

/-- The linkage proof supplies the selector function (Keccak in the EVM).
    Lookup requires one exact match, including on a hash table hit. -/
structure Endpoint where
  name : String
  canonical : String
  types : List Ty
  deriving Repr, DecidableEq

def Program.endpoints (p : Program) : List Endpoint :=
  (p.base.contract.methods.map fun m => ⟨m.name,m.canonical,m.inputs⟩) ++
  (p.methods.map fun e => ⟨e.name,e.canonical,e.inputs⟩)

def word (bytes : List Nat) : Nat :=
  bytes.foldl (fun acc x => acc * 256 + x) 0

/-- Static ABI, including Solidity's acceptance of trailing calldata and
    rejection of dirty address, bool and narrow-integer words. -/
def decode : List Ty → List Nat → Option (List Nat)
  | [],_ => some []
  | t :: ts,bs => do
    let chunk := bs.take 32
    let n := word chunk
    guard (chunk.length == 32 && t.fits n)
    return n :: (← decode ts (bs.drop 32))

def Program.route (p : Program) (selector : String → Nat) (bytes : List Nat) :
    Target × List Nat :=
  if bytes.isEmpty then (.empty,[])
  else if bytes.length < 4 || bytes.any (· ≥ 256) then (.invalid,[])
  else
    let tag := word (bytes.take 4)
    match p.endpoints.filter (fun ep => selector ep.canonical == tag) with
    | [ep] =>
      match decode ep.types (bytes.drop 4) with
      | some args => (.named ep.name,args)
      | none => (.invalid,[])
    | _ => (.invalid,[])

theorem Program.receive_iff (p : Program) (selector : String → Nat) (bytes : List Nat) :
    (p.route selector bytes).1 = .empty ↔ bytes = [] := by
  cases bytes with
  | nil => simp [route]
  | cons x xs =>
    simp only [route,List.isEmpty_cons,Bool.false_eq_true,↓reduceIte,List.cons_ne_nil,iff_false]
    split
    · exact Target.noConfusion
    split
    · split <;> exact Target.noConfusion
    · exact Target.noConfusion

theorem Program.miss {p : Program} {selector : String → Nat} {bytes : List Nat}
    (nonempty : bytes ≠ [])
    (miss : ∀ ep ∈ p.endpoints, selector ep.canonical ≠ word (bytes.take 4)) :
    p.route selector bytes = (.invalid,[]) := by
  have h : p.endpoints.filter (fun ep => selector ep.canonical == word (bytes.take 4)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro ep mem
    simp [miss ep mem]
  simp [route,nonempty,h]

theorem Program.invalid (p : Program) (a : Ambient) (c : Context) (rs : List Answer) :
    p.execute .invalid a c rs = reject rs := rfl

end FormalEVM.DSL.Service
