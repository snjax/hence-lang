import FormalEVM.Proof.Account.Load
import FormalEVM.Proof.Account.Suffix
import FormalEVM.Proof.InlineResult

namespace FormalEVM.Proof.Account
open EVM
set_option maxRecDepth 6000
set_option maxHeartbeats 800000

variable {i : Input} {s : Storage.State} {e : Storage.Env} {pre : Bytes} {cost n : Nat}

theorem written (p : Storage.Plain (pre ++ finish true) i e {} s cost
    ⟨pre.length,[n],[]⟩ (s.touch e.caller)) (gas : Nat) :
    Storage.run (pre ++ finish true) i e gas s = writeResult s e (cost+5) n gas :=
  stored (Storage.join p (writePath pre i e _ n)) gas

theorem checked (p : Storage.Plain (pre ++ finish false) i e {} s cost
    ⟨pre.length,[0,n],[]⟩ (s.touch e.caller)) (target : 49 ∈ jumpdests (pre ++ finish false))
    (gas : Nat) :
    Storage.run (pre ++ finish false) i e gas s = writeResult s e (cost+13+5) n gas := by
  let guardCode : Bytes := [0x60,49,0x57]
  have image : pre ++ finish false = (pre ++ guardCode) ++ finish true :=
    (List.append_assoc _ _ _).symm
  have q := Storage.join p (Storage.Path.ofPure (checkResult pre i 0 n target))
  rw [ite_eq_left rfl,image,show pre.length+3 = (pre ++ guardCode).length by simp [guardCode]] at q
  rw [image]
  exact written q gas

def prices (plain : Bool) : Prices :=
  ⟨106,if plain then 70 else 83,fun _ _ => 99,68,false,none⟩

variable {r w fee peak : Nat} {plain : Bool} {m : DSL.Method} {b : Bytes}

theorem updated (p : Path (runtime plain r w b) i {} 63 ⟨57,[x i],[]⟩)
    (dest : 49 ∈ jumpdests (runtime plain r w b)) (inline : InlineResult plain m b fee peak)
    (s : Storage.State) (e : Storage.Env) (word : s.current e.caller < modulus) (gas : Nat) :
    Storage.run (runtime plain r w b) i e gas s =
      updateResult (prices plain).updateCost s e fee gas (evaluate m.result s e i) := by
  have head := Storage.join (Storage.Path.ofPure p)
    (loadUpdate r w (b ++ finish plain) i e s)
  rw [← Nat.add_assoc] at head
  let pre := front r w ++ b
  have image : runtime plain r w b = pre ++ finish plain := (List.append_assoc _ _ _).symm
  cases plain
  · change Inline m b fee peak at inline
    obtain ⟨bad,result,h,path⟩ := inline.execute (s.current e.caller) (x i) word (xWord i)
      (front r w) (finish false) [] i [] (by simpa using inline.fits.2)
    have body : Storage.Plain (runtime false r w b) i e {} s (65 + load s e.caller + fee)
        ⟨pre.length,[bad,result],[]⟩ (s.touch e.caller) := by
      rw [show pre.length = (front r w).length + b.length from List.length_append]
      exact Storage.join head (Storage.Path.ofPure path)
    have value : evaluate m.result s e i = if bad = 0 then some result else none := h
    rw [value]
    split
    next ok =>
      subst bad
      rw [image] at body dest ⊢
      have final := checked body dest gas
      rw [show 65 + load s e.caller + fee + 13 + 5 = 83 + load s e.caller + fee by omega] at final
      exact final
    next no =>
      have branch := checkResult pre i bad result (image ▸ dest)
      rw [ite_eq_right no,← image] at branch
      have denied := abort (fused := false) (r := r) (w := w) (b := [0x33,0x54] ++ (b ++ finish false))
        (Storage.join body (Storage.Path.ofPure branch)) (by simp) gas
      rw [show 65 + load s e.caller + fee + 13 + 5 = 83 + load s e.caller + fee by omega] at denied
      exact denied
  · change InlinePlain m b fee peak at inline
    obtain ⟨result,h,path⟩ := inline.execute (s.current e.caller) (x i) word (xWord i)
      (front r w) (finish true) [] i [] (by simpa using inline.fits.2)
    have body : Storage.Plain (runtime true r w b) i e {} s (65 + load s e.caller + fee)
        ⟨pre.length,[result],[]⟩ (s.touch e.caller) := by
      rw [show pre.length = (front r w).length + b.length from List.length_append]
      exact Storage.join head (Storage.Path.ofPure path)
    have value : evaluate m.result s e i = some result := h
    rw [value]
    rw [image] at body ⊢
    have final := written body gas
    rw [show 65 + load s e.caller + fee + 5 = 70 + load s e.caller + fee by omega] at final
    exact final

end FormalEVM.Proof.Account
