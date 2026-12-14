import FormalEVM.DSL.Attempt
import FormalEVM.DSL.Examples.LiquidityRequired

namespace FormalEVM.DSL.Examples.Liquidity

open V1 (Direction pull push replies request exactIn exactOut settledPlan)

def outAmount (d : Direction) (s : State) (dx : Nat) := exactIn (s d.input) (s d.output) dx
def inAmount (d : Direction) (s : State) (dy : Nat) := exactOut (s d.input) (s d.output) dy

/-- Independent mathematical graph of every successful method. For writes,
    the indices fix the exact ABI request and replies, the returned value,
    the external calls and events and the state including all other LPs.
    Views have no effects and evaluate their declared output expression. -/
inductive Success (s : State) (lp : Nat) :
    String → List Nat → Bool → List Reply → Plan → State → Prop
  | seed {a b : Nat} : a < 2^256 → b < 2^256 → S s = 0 → 0 < a → 0 < b → lp ≠ 0 → lp ≠ 256 →
      Success s lp "seed" [a,b] false replies (seedPlan lp a b) (Liquidity.seed s lp a b)
  | provide {m a b : Nat} :
      m < 2^256 → a < 2^256 → b < 2^256 → 0 < S s → 0 < m → m ≤ 10^36 - S s →
      lp ≠ 0 → lp ≠ 256 → charge (X s) m (S s) ≤ a → charge (Y s) m (S s) ≤ b →
      Success s lp "provide" [m,a,b] false replies (adding s lp m) (Liquidity.provide s lp m)
  | remove {m a b : Nat} :
      m < 2^256 → a < 2^256 → b < 2^256 → 0 < m → m ≤ U s lp → lp ≠ 0 → lp ≠ 256 →
      a ≤ payout (X s) m (S s) → b ≤ payout (Y s) m (S s) →
      0 < payout (X s) m (S s) + payout (Y s) m (S s) →
      payout (X s) m (S s) < 2^256 → payout (Y s) m (S s) < 2^256 →
      Success s lp "remove" [m,a,b] false replies (exiting s lp m) (Liquidity.remove s lp m)
  | transfer {dst m : Nat} :
      dst < 2^160 → m < 2^256 → lp ≠ 0 → dst ≠ 0 → dst ≠ 256 → m ≤ U s lp →
      Success s lp "transfer" [dst,m] false [] (transferPlan lp dst m) (Liquidity.transfer s lp dst m)
  | swap (d : Direction) {dx minimum : Nat} :
      dx < 2^256 → minimum < 2^256 → 0 < s d.input → 0 < s d.output → 0 < minimum →
      minimum ≤ exactIn (s d.input) (s d.output) dx → lp ≠ 256 →
      exactIn (s d.input) (s d.output) dx < 2^256 →
      Success s lp d.swap [dx,minimum] false replies
        (settledPlan d lp dx (outAmount d s dx) (outAmount d s dx))
        (d.update s dx (outAmount d s dx))
  | buy (d : Direction) {dy maximum : Nat} :
      dy < 2^256 → maximum < 2^256 → 0 < s d.input → 0 < dy → dy < s d.output →
      exactOut (s d.input) (s d.output) dy ≤ maximum → lp ≠ 256 →
      Success s lp d.buy [dy,maximum] false replies
        (settledPlan d lp (inAmount d s dy) dy (inAmount d s dy))
        (d.update s (inAmount d s dy) dy)
  | read {name : String} {args : List Nat} {static : Bool} {m : Method} {n : Nat} :
      Liquidity.method name = some m → m.body = [] → m.toSignature.accepts args = true →
      m.outputValue {args,sender := lp,read := s,static} = some n →
      Success s lp name args static [] {result := .success n} s

variable {s t : State} {lp n : Nat} {p : Plan} {rs : List Reply} {static : Bool}
  {name : String} {args : List Nat}

theorem Success.returns (h : Success s lp name args static rs p t) :
    ∃ n, p.result = .success n := by
  cases h <;> exact ⟨_,rfl⟩

theorem Success.attempt (h : Success s lp name args static rs p t) (pre : Valid s)
    (user : lp < 2^160) :
    Liquidity.attempt name {args,sender := lp,read := s,static} rs = some p := by
  unfold Contract.attempt
  cases h with
  | seed wa wb vacant pa pb valid other =>
    rw [seed_lookup]; exact execute_seed user valid other wa wb pa pb vacant
  | provide wire wa wb active pos cap valid other ha hb =>
    rw [provide_lookup]; exact execute_provide user valid other wire wa wb active pos cap ha hb
  | remove wire wa wb pos fits valid other ha hb nonzero fa fb =>
    rw [remove_lookup]
    exact execute_remove pre user valid other wire wa wb pos fits ha hb nonzero fa fb
  | transfer target wire valid nonzero other fits =>
    rw [transfer_lookup]; exact execute_transfer user valid target nonzero other wire fits
  | swap d wire limit hx hy pos enough other fit =>
    rw [swap_lookup]; exact V1.execute_in d user other wire limit pos hx hy fit enough
  | buy d wire limit hx pos hy enough other =>
    rw [buy_lookup]; exact V1.execute_out d user other wire limit pos hx hy enough
  | read found body accepted value =>
    rw [found]
    simp only [Method.execute_pure (ctx := {args,sender := lp,read := s,static}) body accepted]
    simp [value,Outcome.ofValue]

private theorem known {n : Nat} (ok : p.result = .success n) (post : Valid t)
    (equations : Equations p.updates s t) (closed : ∀ k, Update.unknown k ∉ p.updates) :
    Valid t ∧ ∀ q, p.realizes Liquidity s q ↔ q = t := by
  refine ⟨post,fun q => ?_⟩
  simp only [Plan.realizes,ok]
  constructor
  · rintro ⟨writes,_⟩
    exact funext fun k => writes.agree equations (closed k)
  · rintro rfl
    exact ⟨equations,post.invariant⟩

private theorem settled (pre : Valid s) (d : Direction) {dy : Nat}
    (pos : 0 < s d.input) (bound : dy < s d.output) (dx result : Nat) :
    Valid (d.update s dx dy) ∧ ∀ q, (settledPlan d lp dx dy result).realizes Liquidity s q ↔
      q = d.update s dx dy := by
  exact known (n := result) rfl (trade_valid pre d pos bound dx)
    ((d.equations_iff _ _ _ _).mpr ⟨Nat.le_of_lt bound,rfl⟩)
    (by simp [settledPlan])

/-- Every system of successful equations has exactly one solution. -/
theorem Success.solved (h : Success s lp name args static rs p t) (pre : Valid s) :
    Valid t ∧ ∀ q, p.realizes Liquidity s q ↔ q = t := by
  cases h with
  | seed _ _ vacant pa pb _ _ =>
    exact known (n := 0) rfl (pre.seed _ vacant pa pb) (seed_equations _ _ _ _)
      (by simp [seedPlan])
  | provide _ _ _ active _ _ _ _ _ _ =>
    exact known (n := 0) rfl (pre.provide _ _ active) (provide_equations _ _ _)
      (by simp [adding,providePlan])
  | remove _ _ _ pos fits _ _ _ _ _ _ _ =>
    exact known (n := 0) rfl (pre.remove fits pos) (remove_equations pre fits)
      (by simp [exiting,removePlan])
  | transfer _ _ _ _ _ fits =>
    exact ⟨pre.transfer _ fits,fun _ => (transfer_iff pre).trans (and_iff_right fits)⟩
  | swap d _ _ hx hy _ _ _ _ => exact settled pre d hx (V1.input_bound hx hy _) _ _
  | buy d _ _ hx _ hy _ _ => exact settled pre d hx hy _ _
  | read _ _ _ _ =>
    exact ⟨pre,fun q => by
      change (Equations [] s q ∧ _) ↔ _
      rw [Equations.nil_iff]
      exact ⟨And.left,fun eq => ⟨eq,eq.symm ▸ pre.invariant⟩⟩⟩

theorem Success.noDilution (h : Success s lp name args static rs p t) (pre : Valid s) :
    NoDilution s t := by
  cases h with
  | seed _ _ vacant _ _ _ _ => exact (rates_seed pre _ _ _ vacant).noDilution
  | provide _ _ _ active _ _ _ _ _ _ => exact (rates_provide _ _ active).noDilution
  | remove => exact (rates_remove _ _ _).noDilution
  | transfer => exact (rates_transfer _ _ _ _).noDilution
  | swap d _ _ hx hy _ _ _ _ =>
    exact trade_value _ d (V1.input_fair hx _ _) (Nat.le_of_lt (V1.input_bound hx hy _))
  | buy d _ _ _ _ hy _ _ =>
    exact trade_value _ d (V1.output_fair hy _) (Nat.le_of_lt hy)
  | read => exact NoDilution.refl _

end FormalEVM.DSL.Examples.Liquidity
