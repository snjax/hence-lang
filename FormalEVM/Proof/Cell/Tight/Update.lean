import FormalEVM.Proof.Cell.Tight.Load
import FormalEVM.Proof.Cell.Tight.Suffix
import FormalEVM.Proof.InlineResult

namespace FormalEVM.Proof.Cell.Tight
open EVM
set_option maxRecDepth 6000
set_option maxHeartbeats 800000

variable {i : Input} {s : Storage.State} {e : Storage.Env} {pre : Bytes} {cost n : Nat}

theorem written (p : Storage.Plain (pre ++ finish true) i e {} s cost
    ⟨pre.length,[n],[]⟩ (s.touch 0)) (gas : Nat) :
    Storage.run (pre ++ finish true) i e gas s = writeResult s e (cost+5) n gas :=
  stored (Storage.join p (Storage.Path.ofPure (writePath pre i n))) gas

theorem checked (p : Storage.Plain (pre ++ finish false) i e {} s cost
    ⟨pre.length,[0,n],[]⟩ (s.touch 0)) (target : 26 ∈ jumpdests (pre ++ finish false))
    (gas : Nat) :
    Storage.run (pre ++ finish false) i e gas s = writeResult s e (cost+13+5) n gas := by
  let guardCode : Bytes := [0x60,26,0x57]
  have image : pre ++ finish false = (pre ++ guardCode) ++ finish true :=
    (List.append_assoc _ _ _).symm
  have q := Storage.join p (Storage.Path.ofPure (checkResult pre i 0 n target))
  rw [ite_eq_left rfl,image,show pre.length+3 = (pre ++ guardCode).length by simp [guardCode]] at q
  rw [image]
  exact written q gas

def prices (plain : Bool) : Prices :=
  ⟨61,if plain then 82 else 95,fun r i => if sig i = r then 53 else 74,74,false⟩

variable {r w fee peak : Nat} {plain : Bool} {m : DSL.Method} {b : Bytes}

theorem updated (p : Path (runtime plain r w b) i {} 69 ⟨47,[],[]⟩)
    (dest : 26 ∈ jumpdests (runtime plain r w b)) (inline : InlineResult plain m b fee peak)
    (s : Storage.State) (word : s.current 0 < modulus) (e : Storage.Env) (gas : Nat) :
    Storage.run (runtime plain r w b) i e gas s =
      updateResult (prices plain).updateCost s e fee gas (evaluate m.result s i) := by
  have head := Storage.join (Storage.Path.ofPure (p.trans (beforeWrite r w (b ++ finish plain) i)))
    (loadUpdate r w (b ++ finish plain) i e s)
  let pre := front r w ++ b
  have image : runtime plain r w b = pre ++ finish plain := (List.append_assoc _ _ _).symm
  cases plain
  · change Inline m b fee peak at inline
    obtain ⟨bad,result,h,path⟩ := inline.execute (s.current 0) (x i) word (xWord i)
      (front r w) (finish false) [] i [] (by simpa using inline.fits.2)
    have body : Storage.Plain (runtime false r w b) i e {} s (77 + load s + fee)
        ⟨pre.length,[bad,result],[]⟩ (s.touch 0) := by
      rw [show pre.length = (front r w).length + b.length from List.length_append]
      exact Storage.join head (Storage.Path.ofPure path)
    have value : evaluate m.result s i = if bad = 0 then some result else none := h
    rw [value]
    split
    next ok =>
      subst bad
      rw [image] at body dest ⊢
      have final := checked body dest gas
      rw [show 77 + load s + fee + 13 + 5 = 95 + load s + fee by omega] at final
      exact final
    next no =>
      have branch := checkResult pre i bad result (image ▸ dest)
      rw [ite_eq_right no,← image] at branch
      have denied := abort (Storage.join body (Storage.Path.ofPure branch)) (by simp) gas
      rw [show 77 + load s + fee + 13 + 5 = 95 + load s + fee by omega] at denied
      exact denied
  · change InlinePlain m b fee peak at inline
    obtain ⟨result,h,path⟩ := inline.execute (s.current 0) (x i) word (xWord i)
      (front r w) (finish true) [] i [] (by simpa using inline.fits.2)
    have body : Storage.Plain (runtime true r w b) i e {} s (77 + load s + fee)
        ⟨pre.length,[result],[]⟩ (s.touch 0) := by
      rw [show pre.length = (front r w).length + b.length from List.length_append]
      exact Storage.join head (Storage.Path.ofPure path)
    have value : evaluate m.result s i = some result := h
    rw [value]
    rw [image] at body ⊢
    have final := written body gas
    rw [show 77 + load s + fee + 5 = 82 + load s + fee by omega] at final
    exact final

end FormalEVM.Proof.Cell.Tight
