import FormalEVM.DSL.Fixed.Bounds
import FormalEVM.ThreePool.Projection

/-! Reusable value summaries for the arithmetic and vector primitives of
the pool DSL. The endpoint checker consumes the same rules for every action. -/
namespace FormalEVM.ThreePool.Words
open DSL DSL.Fixed DSL.ThreePool DSL.ThreePool.Math
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

theorem divide {x y z} : Optional InWord (mulDiv x y z) := by
  unfold mulDiv
  derive_bounds [] <;> assumption

theorem amp {a b i j t} (aok : InWord a) (bok : InWord b)
    (endok : InWord j) (nowok : InWord t) : Optional InWord (ramp a b i j t) := by
  unfold ramp
  derive_bounds [] <;> assumption

theorem zip {a b} (ok : Triple.Fits a) : Optional Triple.Fits (zipCoins sub a b) := by
  unfold zipCoins
  derive_bounds []
  all_goals simp only [Triple.Fits] at *
  all_goals simp_all only [InWord, and_self]

theorem settled {a b amp rate admin d0 d1} (ok : Triple.Fits b) :
    Optional (fun n => Triple.Fits n.reserves) (settle a b amp rate admin d0 d1) := by
  unfold settle
  derive_bounds [zip ?_] <;> assumption

theorem minted {a b amp rate admin supply d0} (ok : Triple.Fits b) :
    Optional (fun n => Triple.Fits n.reserves) (mint a b amp rate admin supply d0) := by
  unfold mint
  derive_bounds [settled ?_] <;> assumption

theorem burned {a b amp rate admin supply} (ok : Triple.Fits a) :
    Optional (fun n => Triple.Fits n.reserves) (burn a b amp rate admin supply) := by
  unfold burn
  derive_bounds [zip ?_, settled ?_] <;> assumption

theorem indexed {t : Triple} {i} (ok : t.Fits) : InWord (t.get i) := by
  unfold Triple.get
  split <;> simp_all [InWord, Triple.Fits]

theorem updated {t : Triple} {i n} (ok : t.Fits) (word : InWord n) : (t.set i n).Fits := by
  unfold Triple.set
  split <;> simp_all [InWord, Triple.Fits]

theorem read {req} : Flow.All InWord (Assets.read req) := by
  unfold Assets.read
  apply Flow.All.call
  intro r
  split
  · split
    · exact ‹_›
    · trivial
  · trivial

theorem vector {f} (safe : ∀ i, Flow.All InWord (f i)) :
    Flow.All Triple.Fits (each f) := by
  unfold each
  derive_bounds [safe _]
  exact ⟨by assumption, by assumption, by assumption⟩

set_option maxHeartbeats 8000000
set_option maxRecDepth 16384
theorem tripleFits {t : Triple} : t.x < 2^256 ∧ t.y < 2^256 ∧ t.z < 2^256 ↔ t.Fits := Iff.rfl
theorem maintained : Stable (IR.Auto.FrameProof.Words storage) methods := by
  verify_bounds methods with [IR.Auto.FrameProof.Words, storage, List.forall_mem_cons,
    List.not_mem_nil, false_implies, Triple.Fits, EVM.modulus, emit, commit, Pool.amp, Pool.funds]
    using [amp ?_ ?_ ?_ ?_, vector ?_, divide, read, zip ?_, minted ?_, burned ?_] finish
    try simp only [tripleFits]
    repeat' first
      | assumption
      | apply read
      | apply indexed
      | apply updated
      | apply And.intro
      | (exact Nat.lt_trans (by assumption : _ < 2^160) (by decide))
      | decide
    all_goals simp_all
end FormalEVM.ThreePool.Words
