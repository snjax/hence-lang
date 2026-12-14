import FormalEVM.DSL.Examples.StableTotal

namespace FormalEVM.DSL.Examples.Stable
open StableMath

variable {p : Route} {s : State} {sender amount minimum d v : Nat}

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 6000 in
theorem static_swap (q : Priced p s amount minimum d v) (other : sender ≠ 257) :
    Stable.attempt p.name {args := [amount,minimum],sender,read := s,static := true} [] =
    some {result := .failure .staticViolation} := by
  have minFit := Nat.lt_of_le_of_lt q.enough q.fit
  have enough := q.enough
  have upper := fee_bound (p.y s - v)
  simp [payout,fee] at enough upper
  simp [Contract.attempt,Terms.lookup,Terms.method,Terms.check,Terms.guard,Terms.dx,Terms.r,
    Terms.w,Terms.u,Terms.gross,Terms.charge,Terms.cut,Terms.paid,
    Method.execute,Signature.accepts,Ty.fits,q.wire,minFit,
    List.foldlM,Frame.step,Frame.apply,enabled,Expr.eval,Terms.eval_d,Terms.eval_v p q.hd,
    q.hd,q.hv,read_x,read_y,read_z,q.positive,q.limit,q.hx,q.hy,q.hz,q.gain,Nat.le_of_lt q.gain,
    other,upper,Nat.ne_of_gt (unit_pos p.output),enough,Frame.fail,Frame.close]

private theorem append_swap (prior : History empty s) (q : Priced p s amount minimum d v)
    (gross : Nat) (eq : p.y s - v = gross) :
    History empty (post p s amount gross) := by
  subst gross
  have valid := (prior.progress Valid.initial).1
  have ok := (q.admits_iff (sender := 300) valid.1 (by decide) (by decide)).mpr ⟨rfl,rfl⟩
  exact prior.call ((Contract.enter_free ..).mpr ok)

/- A three-asset history using every direction and both output scales.
   The numbers are untrusted candidate witnesses. The kernel checks the
   adjacent polynomial tests and the ABI conditions for every exchange. -/
private def genesis := seeded 301 (10^12)

private theorem issued : History empty genesis := by
  have ok := (seed_iff (lp := 301) (lots := 10^12) (by decide) (by decide) (by decide)
    (by decide)).mpr ⟨rfl,rfl⟩
  exact (History.start empty).call ((Contract.enter_free ..).mpr ok)

private theorem quoteAB :
    Priced .ab genesis (10^21) 999599500 3000000000000000000000000 999000000499750374437969 := by
  constructor <;> first | decide +kernel | unfold Boundary.Crosses; decide +kernel

private def one := post .ab genesis (10^21) 999999500249625562031
private theorem settledAB : History empty one :=
  append_swap issued quoteAB _ (by decide +kernel)

example : Stable.admits "swapAB" (request genesis 300 (10^21) 999599500) replies
    {result := .success 999599500,
     trace := [.call 30 Terms.pull [300,257,10^21] (.certified "Token") .closed (.returned 1),
               .call 40 Terms.push [300,999599500] (.certified "Token") .closed (.returned 1),
               .log "Exchange" [300,30,40,10^21,999599500,199999]]} one := by
  apply (quoteAB.admits_iff (seeded_valid (by decide) _) (by decide) (by decide)).mpr
  exact ⟨by decide +kernel,rfl⟩


private theorem quoteBC :
    Priced .bc one (10^9) 999599999 3000000200001349636335070 999000000000100300737079 := by
  constructor <;> first | decide +kernel | unfold Boundary.Crosses; decide +kernel

private def two := post .bc one (10^9) 999999999899699262921
private theorem settledBC : History empty two :=
  append_swap settledAB quoteBC _ (by decide +kernel)

private theorem quoteCA :
    Priced .ca two (10^9) 999600499450779614319 3000000400003349353416221 999999999500349360129733 := by
  constructor <;> first | decide +kernel | unfold Boundary.Crosses; decide +kernel

private def three := post .ca two (10^9) 1000000499650639870267
private theorem settledCA : History empty three :=
  append_swap settledBC quoteCA _ (by decide +kernel)

private theorem quoteAC :
    Priced .ac three (10^18) 999599 3000000600003449290257582 999999200002000499499376 := by
  constructor <;> first | decide +kernel | unfold Boundary.Crosses; decide +kernel

private def four := post .ac three (10^18) 999999999500500624
private theorem settledAC : History empty four :=
  append_swap settledCA quoteAC _ (by decide +kernel)

private theorem quoteCB :
    Priced .cb four (10^10) 9995950045 3000000600205448790859150 990000250475795667467531 := by
  constructor <;> first | decide +kernel | unfold Boundary.Crosses; decide +kernel

private def five := post .cb four (10^10) 9999950025204332532469
private theorem settledCB : History empty five :=
  append_swap settledAC quoteCB _ (by decide +kernel)

private theorem quoteBA :
    Priced .ba five (10^6) 999605045417641824 3000002600205716011254762 1000000199495401853641237 := by
  constructor <;> first | decide +kernel | unfold Boundary.Crosses; decide +kernel

private def six := post .ba five (10^6) 1000005047436616470
private theorem settledBA : History empty six :=
  append_swap settledCB quoteBA _ (by decide +kernel)

example : Valid six := (settledBA.progress Valid.initial).1

end FormalEVM.DSL.Examples.Stable
