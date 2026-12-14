import FormalEVM.DSL.CurveLP.State
import FormalEVM.LP.Layout

namespace FormalEVM.CurveLP
open EVM DSL.CurveLP
open LP (units limit)
set_option maxHeartbeats 550000
set_option maxRecDepth 10000

def metaKey : Nat := 9 * 2^157
def nameKey : Nat := 10 * 2^157
def extraKey : Nat := 11 * 2^157
def symbolKey : Nat := 12 * 2^157

def packed (d u v : Nat) := ((v <<< 16) ||| (u <<< 8)) ||| d

/-- Only words belonging to the logical string are visible. A shorter name
    need not clear an unused second word. The first word is always normalized. -/
structure Details (t : Storage.State) (issuer digits u v x y z : Nat) : Prop where
  owner : t.current 0 = issuer
  header : t.current metaKey = packed digits u v
  name : t.current nameKey = x
  extra : 32 < u → t.current extraKey = y
  symbol : t.current symbolKey = z

abbrev Info (t : Storage.State) (s : DSL.State) :=
  Details t (minter s) (precision s) (s (.scalar "tokenName")) (s (.scalar "tokenSymbol"))
    (s (.scalar "tokenName$0")) (s (.scalar "tokenName$1")) (s (.scalar "tokenSymbol$0"))

structure Represents (live : LP.Scope) (t : Storage.State) (s : DSL.State) : Prop where
  ledger : LP.Represents live t s
  info : Info t s

def Reserved (k : Nat) := k = 0 ∨ 2^160 + 1 < k ∧ k < 2^161

variable {live : LP.Scope} {t r : Storage.State} {s : DSL.State} {k a b n : Nat}

theorem Represents.same (h : Represents live t s) (eq : r.current = t.current) :
    Represents live r s := by
  refine ⟨h.ledger.same eq,?_⟩
  obtain ⟨a,b,c,d,e⟩ := h.info
  exact ⟨eq ▸ a,eq ▸ b,eq ▸ c,fun hw => eq ▸ d hw,eq ▸ e⟩

theorem Details.same {a d u v x y z : Nat} (h : Details t a d u v x y z)
    (eq : ∀ k, Reserved k → r.current k = t.current k) : Details r a d u v x y z := by
  constructor
  · exact (eq 0 (by unfold Reserved; decide +kernel)).trans h.owner
  · exact (eq metaKey (by unfold Reserved; decide +kernel)).trans h.header
  · exact (eq nameKey (by unfold Reserved; decide +kernel)).trans h.name
  · exact fun hw => (eq extraKey (by unfold Reserved; decide +kernel)).trans (h.extra hw)
  · exact (eq symbolKey (by unfold Reserved; decide +kernel)).trans h.symbol

theorem Reserved.units (h : Reserved k) (ha : a < 2^160) : k ≠ units a := by
  unfold Reserved at h
  unfold LP.units
  omega

theorem Reserved.limit (h : Reserved k) (a b : Nat) : k ≠ limit a b := by
  unfold Reserved at h
  have := LP.limit_ge a b
  omega

theorem Reserved.supply (h : Reserved k) : k ≠ 1 := by
  unfold Reserved at h
  omega

theorem Represents.move (h : Represents live t s) (ha : a < 2^160) (hb : b < 2^160)
    (e : Storage.Env) (n : Nat) :
    Represents live (LP.moved t e a b n) (DSL.LP.transfer s a b n) := by
  refine ⟨h.ledger.move ha hb e n,h.info.same ?_⟩
  intro k hk
  rw [LP.moved,LP.credited,Storage.State.store_other _ _ (hk.units hb)]
  change (LP.debited t e a n).current k = _
  rw [LP.debited,Storage.State.store_other _ _ (hk.units ha)]
  rfl

theorem Represents.approve (h : Represents live t s) (sep : LP.Separate live) (pair : live a b)
    (e : Storage.Env) (n : Nat) :
    Represents live (t.store e (limit a b) n) (DSL.LP.approve s a b n) := by
  refine ⟨h.ledger.approve sep pair e n,h.info.same ?_⟩
  intro k hk
  exact Storage.State.store_other _ _ (hk.limit a b)

end FormalEVM.CurveLP
