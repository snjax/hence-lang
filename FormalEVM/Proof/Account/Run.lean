import FormalEVM.Proof.Account.Dispatch
import FormalEVM.Proof.Account.Update

namespace FormalEVM.Proof.Account
open EVM
set_option maxRecDepth 8000
set_option maxHeartbeats 800000

variable {plain : Bool} {m : DSL.Method} {fee peak r w : Nat} {b : Bytes}

theorem dispatch {gate : Bytes} {p : Prices} {expr : DSL.Expr} (fr : r < 2^32) (fw : w < 2^32)
    (reject : 49 ∈ jumpdests (image r w gate ++ b)) (setter : 53 ∈ jumpdests (image r w gate ++ b))
    (i : Input) (e : Storage.Env) (gas : Nat) (s : Storage.State)
    (charges : p.viewCost = 106 ∧ p.short = 68 ∧ p.miss = (fun _ _ => 99))
    (update : Path (image r w gate ++ b) i {} 63 ⟨57,[x i],[]⟩ → s.current e.caller < modulus →
      Storage.run (image r w gate ++ b) i e gas s = answer p s e fee gas expr i)
    (word : read 4 i.data = w → i.value = 0 ∧ 36 ≤ i.data.length → s.current e.caller < modulus) :
    Storage.run (image r w gate ++ b) i e gas s = receipt p r w expr fee i e gas s := by
  rw [show image r w gate ++ b = image r w (gate ++ b) from List.append_assoc _ _ _]
    at reject setter update ⊢
  have first := route i fw setter
  unfold receipt
  rw [charges.1,charges.2.1,charges.2.2]
  split
  next hit =>
    rw [ite_eq_left (show sig i = w from hit)] at first
    have path := first.trans (writeGate i reject)
    split
    next ok =>
      rw [ite_eq_left ((invalid_iff _).mpr ok)] at path
      exact update path (word hit ok)
    next bad =>
      rw [ite_eq_right (mt (invalid_iff _).mp bad)] at path
      exact abort (Storage.Path.ofPure path) (by simp) gas
  next other =>
    rw [ite_eq_right (show sig i ≠ w from other)] at first
    have path := first.trans (readGate i fr reject)
    split
    next ok =>
      rw [ite_eq_left ((miss_iff _ _).mpr ok)] at path
      exact readResult path s e gas
    next bad =>
      rw [ite_eq_right (mt (miss_iff _ _).mp bad)] at path
      exact abort (Storage.Path.ofPure path) (by simp) gas

theorem run (fr : r < 2^32) (fw : w < 2^32)
    (reject : 49 ∈ jumpdests (runtime plain r w b))
    (setter : 53 ∈ jumpdests (runtime plain r w b))
    (inline : InlineResult plain m b fee peak)
    (i : Input) (e : Storage.Env) (gas : Nat) (s : Storage.State)
    (word : read 4 i.data = w → i.value = 0 ∧ 36 ≤ i.data.length → s.current e.caller < modulus) :
    Storage.run (runtime plain r w b) i e gas s = receipt (prices plain) r w m.result fee i e gas s := by
  exact dispatch (gate := [0x33,0x54]) (b := b ++ finish plain) fr fw reject setter i e gas s ⟨rfl,rfl,rfl⟩
    (fun path valid => updated (r := r) (w := w) (b := b) (plain := plain) path reject inline s e valid gas) word

end FormalEVM.Proof.Account
