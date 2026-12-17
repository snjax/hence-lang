import FormalEVM.CurveLP.Headers
import FormalEVM.CurveLP.Code

namespace FormalEVM.CurveLP
open EVM IR
set_option maxHeartbeats 2600000
set_option maxRecDepth 14000

def body (m : Method) := Indexed.body (start m) (size m)
def search (i : Input) := if Indexed.slot (Region.sig i) = 0 then 63 else 40
def price (m : Method) := (if Indexed.slot (selector m) = 0 then 63 else 40) + Indexed.price (size m)
def miss (i : Input) : Option Method → Nat
  | some m => search i + Indexed.price (size m) + 5
  | none => search i + 5

def badFee (i : Input) := miss i (dispatch i)

theorem rejectValid : Region.reject code 48 = true := by decide +kernel

private theorem table : Indexed.check code = true := by decide +kernel

private theorem safe : ∀ idx : Fin 32, Indexed.entry code idx ∈ jumpdests code := by
  rw [destinations]
  decide +kernel

private theorem positions : ∀ idx : Fin 32, Indexed.entry code idx =
    if idx.val = 0 then 60 else ((bucket idx).map start).getD 48 := by decide +kernel

private theorem guards (m : Method) :
    Indexed.guard code (start m) (selector m) (size m) 48 = true := by
  simp only [Indexed.guard,destinations]
  cases m <;> decide +kernel

private theorem splitBucket (i : Input) (tag : Nat) :
    Path code i ⟨60,[tag],[]⟩ 23
      ⟨start (if tag = selector .name then .name else .minter),[tag],[]⟩ := by
  refine Path.first (g := 1) (b := ⟨61,[tag],[]⟩) (by rfl) (by simp) ?_
  refine Path.first (g := 3) (b := ⟨62,[tag,tag],[]⟩) (by rfl) (by simp) ?_
  refine Path.first (g := 3) (b := ⟨67,[selector .name,tag,tag],[]⟩) (Proof.Steps.push4 (by decide +kernel) (by decide +kernel)) (by simp) ?_
  let x := flag (selector .name = tag)
  refine Path.first (g := 3) (b := ⟨68,[x,tag],[]⟩) (by rfl) (by simp) ?_
  refine Path.first (g := 3) (b := ⟨70,[start .name,x,tag],[]⟩) (Proof.Steps.push1 (by decide +kernel) (by decide +kernel)) (by simp) ?_
  have endpc : start (if tag = selector .name then .name else .minter) =
      if x = 0 then 70 + 1 else start .name := by
    by_cases h : tag = selector .name
    · subst tag; rfl
    · simp only [ite_eq_right h,x,flag,ite_eq_right (Ne.symm h)]; rfl
  rw [endpc]
  exact .cons (Proof.Steps.conditional (by rfl) (by rw [destinations]; decide)) (by simp) (.refl _)

private theorem extend (i : Input) (tag slot : Nat)
    (p : Path code i {} 40 ⟨if slot = 0 then 60 else ((bucket slot).map start).getD 48,[tag],[]⟩) :
    Path code i {} (if slot = 0 then 63 else 40)
      ⟨((if slot = 0 then some (if tag = selector .name then .name else .minter)
         else bucket slot).map start).getD 48,[tag],[]⟩ := by
  by_cases h : slot = 0
  · rw [ite_eq_left h] at p
    rw [ite_eq_left h,ite_eq_left h]
    exact p.trans (splitBucket i tag)
  · rw [ite_eq_right h] at p
    rw [ite_eq_right h,ite_eq_right h]
    exact p

theorem lookup (i : Input) :
    Path code i {} (search i) ⟨((dispatch i).map start).getD 48,[Region.sig i],[]⟩ := by
  have p := Indexed.route (i := i) table safe
  have pc := positions ⟨Indexed.slot (Region.sig i), Indexed.bound i⟩
  change Indexed.entry code (Indexed.slot (Region.sig i)) =
      if Indexed.slot (Region.sig i) = 0 then 60
      else ((bucket (Indexed.slot (Region.sig i))).map start).getD 48 at pc
  rw [pc] at p
  exact extend i (Region.sig i) (Indexed.slot (Region.sig i)) p

theorem route (i : Input) (m : Method) (sel : dispatch i = some m) :
    Path code i {} (search i + Indexed.price (size m))
      ⟨if Accepts m i then body m else 48,[],[]⟩ := by
  have p := lookup i
  rw [sel] at p
  have g := Indexed.checkGuard (i := i) (guards m)
  have eq : (if Indexed.invalid i (selector m) (size m) = 0
      then Indexed.body (start m) (size m) else 48) = (if Accepts m i then body m else 48) :=
    ite_congr (propext (checked m i)) (fun _ => rfl) (fun _ => rfl)
  rw [eq] at g
  exact p.trans g

theorem enter {i : Input} {m : Method} (h : Accepts m i) (e : Storage.Env) (s : Storage.State) :
    Storage.Plain code i e {} s (price m) ⟨body m,[],[]⟩ s := by
  have p := route i m (selected h)
  have eq := h.2.2.trans (binding m).1.symm
  have paid : search i + Indexed.price (size m) = price m := by
    unfold search price
    rw [eq]
  rw [ite_eq_left h,paid] at p
  exact Storage.Path.ofPure p

private theorem unknownAt (i : Input) (bad : ∀ m, ¬ Accepts m i) (e : Storage.Env) (s : Storage.State)
    (gas : Nat) (target : Option Method) (h : dispatch i = target) :
    Storage.run code i e gas s = Region.denied s (miss i target) gas := by
  cases target with
  | none =>
    have p := lookup i
    rw [h] at p
    have q : Storage.Plain code i e {} s (search i) ⟨48,[Region.sig i],[]⟩ s :=
      Storage.Path.ofPure p
    exact Region.abort rejectValid (by simp) q gas
  | some m =>
    have p := route i m h
    rw [ite_eq_right (bad m)] at p
    have q : Storage.Plain code i e {} s (search i + Indexed.price (size m)) ⟨48,[],[]⟩ s :=
      Storage.Path.ofPure p
    exact Region.abort rejectValid (by simp) q gas

theorem unknown (i : Input) (bad : ∀ m, ¬ Accepts m i) (e : Storage.Env) (s : Storage.State)
    (gas : Nat) : Storage.run code i e gas s = Region.denied s (badFee i) gas :=
  unknownAt i bad e s gas (dispatch i) rfl

end FormalEVM.CurveLP
