import FormalEVM.DSL.Fixed.Preservation
import FormalEVM.ThreePool.Projection

namespace FormalEVM.ThreePool
open DSL DSL.ThreePool

set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

def Maintained (token : Nat) (a : Pool) := readWidths a ∧ a.token = token

theorem preserved (token : Nat) : Fixed.Invariant (Maintained token) methods := by
  verify_preservation methods with [Maintained, readWidths, emit, commit]

def Bounds (a : Pool) := readWidths a ∧ a.token < 2^160

theorem initialized : Fixed.Initially Bounds init := by
  verify_initial init with [Bounds, readWidths, triple]

/-- This stronger postcondition can be used directly on the admitted
program. It makes no assumptions on the behavior of the LP token or coins. -/
theorem Bounds.safe {a : Pool} {d : Fixed.Endpoint Pool} (h : Bounds a)
    (mem : d ∈ methods) (c : Fixed.Context) (xs : List Nat) :
    Fixed.Flow.All (fun r => Bounds r.state ∧ r.state.token = a.token) (d.admit a c xs) :=
  (preserved a.token d mem a c xs ⟨h.1,rfl⟩).weaken fun _ p =>
    ⟨⟨p.1,p.2.symm ▸ h.2⟩,p.2⟩

theorem Bounds.history {start last : Pool} (h : Bounds start)
    (history : Fixed.History methods start last) : Bounds last ∧ last.token = start.token := by
  obtain ⟨narrow,same⟩ := (preserved start.token).history ⟨h.1,rfl⟩ history
  exact ⟨⟨narrow, same.symm ▸ h.2⟩,same⟩

/-- A valid initialization and an arbitrary history with matching transcripts
preserve the LP token and all address widths. -/
theorem reachable {c : Fixed.Context} {xs : List Nat} {calls : Fixed.Transcript}
    {start last : Pool}
    (ok : (init.init c xs).replay calls = some (.success start))
    (history : Fixed.History methods start last) : Bounds last ∧ last.token = start.token :=
  ((initialized c xs).success ok).history history

open IR.Auto.FrameProof EVM
theorem Ready.bounds {a : Pool} {s : Storage.State} (h : Ready a s) : Bounds a :=
  ⟨h.narrow,h.token⟩

theorem Bounds.ready {a : Pool} {s : Storage.State} (h : Bounds a)
    (fits : Fits storage a s) (valid : s.Valid) : Ready a s :=
  ⟨fits,valid,h.1,h.2⟩

theorem Ready.safe {a : Pool} {s : Storage.State} {d : Fixed.Endpoint Pool}
    (h : Ready a s) (mem : d ∈ methods) (c : Fixed.Context) (xs : List Nat) :
    Fixed.Flow.All (fun r => Bounds r.state ∧ r.state.token = a.token) (d.admit a c xs) :=
  h.bounds.safe mem c xs

/-- Physical storage representation and word validity are independent
obligations. The source invariant alone establishes the narrower fields. -/
theorem Ready.next {a : Pool} {s t : Storage.State} {d : Fixed.Endpoint Pool}
    {c : Fixed.Context} {xs : List Nat} {locked static : Bool} {calls : Fixed.Transcript}
    {r : Fixed.Result Pool} (h : Ready a s) (mem : d ∈ methods)
    (ok : d.run a c xs locked static calls = some (.success r))
    (fits : Fits storage r.state t) (valid : t.Valid) : Ready r.state t := by
  obtain ⟨narrow,same⟩ := (preserved a.token d mem).run ⟨h.narrow,rfl⟩ ok
  exact ⟨fits,valid,narrow,same.symm ▸ h.token⟩

end FormalEVM.ThreePool
