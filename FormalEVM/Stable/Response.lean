import FormalEVM.Stable.Check

namespace FormalEVM.Stable.Transfer
open World World.Execution World.Calls
set_option maxRecDepth 12000
set_option maxHeartbeats 600000

variable {t : Transfer} {p q : Process} {k : Token.Scope} {s : DSL.State} {a : Outcome}

def after (t : Transfer) (p : Process) (a : Outcome) :=
  let q := resume (t.ticket p) a
  next q 49 t.done q.journal

def fail (t : Transfer) (q : Process) :=
  next q 41 ⟨54,t.dest::t.stack,q.cpu.memory⟩ q.journal

theorem Valid.smallStack (v : t.Valid) : (t.dest :: t.stack).length ≤ 6 := by
  have := v.small
  simp; omega

private theorem written (t : Transfer) (bs : Bytes) :
    128 ≤ (EVM.put t.memory 0 (bs.take 32)).length := by
  have := t.fits
  rw [EVM.put]
  split
  · exact this
  · simp [EVM.slice]
    omega

private theorem canonical (t : Transfer) :
    EVM.put t.memory 0 ((EVM.write 32 1).take 32) = t.done.memory := by
  rw [List.take_of_length_le (Nat.le_of_eq (EVM.write_length 32 1))]
  have h : t.memory.drop 32 = t.packet.tail ++ t.scratch := by
    change ((EVM.write 32 (Token.header t.packet.method).selector ++ t.packet.tail) ++
      t.scratch).drop 32 = _
    rw [List.append_assoc]
    simpa only [EVM.write_length] using
      List.drop_left (l₁ := EVM.write 32 (Token.header t.packet.method).selector)
        (l₂ := t.packet.tail ++ t.scratch)
  have wrote : EVM.write 32 1 ≠ [] := by
    intro e; have len := EVM.write_length 32 1; rw [e] at len; contradiction
  simp [EVM.put,EVM.slice,wrote,h,done,List.append_assoc]

private theorem resultWord (t : Transfer) :
    EVM.read 32 t.done.memory = EVM.read 32 (EVM.write 32 1) := by
  unfold done
  dsimp only
  rw [List.append_assoc]
  rfl

private theorem Valid.jumpBack (v : t.Valid) (installed : image q = code) :
    Straight (next q 41 ⟨547,t.dest::t.stack,t.done.memory⟩ q.journal)
      8 (next q 49 t.done q.journal) := by
  let r := next q 41 ⟨547,t.dest::t.stack,t.done.memory⟩ q.journal
  have path : EVM.Path (image r) (Pure.input r.env) r.cpu 8 t.done := by
    rw [show image r = code from installed]
    change EVM.Path code _ ⟨547,t.dest::t.stack,t.done.memory⟩ _ _
    refine EVM.Path.first (b := t.done) (g := 8) ?_ (by have := v.small; simp [done]; omega)
      (.refl _)
    change (if t.dest ∈ EVM.jumpdests code then EVM.Action.next 8 t.done else .exception) = _
    rw [ite_eq_left v.jump]
  have done := Straight.plain path
  simpa only [r,next,Nat.sub_sub] using done

theorem Valid.checked (v : t.Valid) (h : t.site.Result k s p a) (installed : image p = code) :
    let q := resume (t.ticket p) a
    if a.exit.success then Straight q 49 (t.after p a) else Straight q 41 (t.fail q) := by
  let q := resume (t.ticket p) a
  have frame : q.cpu = ⟨532,(if a.exit.success then 1 else 0)::t.dest::t.stack,
      EVM.put t.memory 0 ((data a.exit).take 32)⟩ := rfl
  have imageEq : image q = code := h.image_kept.trans installed
  have checked := Check.checked imageEq frame v.smallStack (written _ _)
  change if a.exit.success then Straight q 49 (t.after p a) else Straight q 41 (t.fail q)
  split
  next yes =>
    rw [show q.returnData = data a.exit from rfl,ite_eq_left yes,(h.success yes).data] at checked
    rw [show data (.returned (EVM.write 32 1)) = EVM.write 32 1 from rfl,EVM.write_length,canonical,resultWord,Check.accepted] at checked
    exact checked.trans (v.jumpBack imageEq)
  next no =>
    rw [ite_eq_right no,Check.failed] at checked
    exact checked

theorem Valid.refusal (v : t.Valid) (installed : image p = code) :
    Straight (t.refused p) 41 (t.fail (t.refused p)) := by
  have frame : (t.refused p).cpu = ⟨532,0::t.dest::t.stack,t.memory⟩ := rfl
  have proof := Check.checked (show image (t.refused p) = code from installed)
    frame v.smallStack t.fits
  rw [Check.failed] at proof
  exact proof

/-- A failed status or ABI check, insufficient gas, or exhaustion of call depth
    restores the enclosing checkpoint. Success returns to the verified JUMPDEST
    with the price scratch space intact. -/
theorem Valid.checkedCall (v : t.Valid) (installed : image p = code)
    (cert : t.site.Enabled k s p) :
    V1.Abort (t.atCall p) ∨ ∃ a, t.site.Result k s p a ∧ a.exit.success = true ∧
      Path (t.atCall p) (t.after p a) := by
  by_cases low : p.env.gas < t.site.fee p
  · exact .inl (v.unaffordable installed low)
  have paid := Nat.le_of_not_gt low
  have bound : (t.dest::t.stack).length ≤ 1022 := Nat.le_trans v.smallStack (by decide)
  by_cases deep : p.journal.depth+1 > 1024
  · refine .inl (V1.Abort.prev ?_ (v.tooDeep installed paid deep))
    rcases V1.aborted (v.refusal installed) with fail|path
    · exact fail
    · exact V1.Abort.prev (rejectTail (p := t.fail (t.refused p)) installed rfl bound) path
  obtain ⟨a,result,path⟩ := v.executed installed paid (by omega) cert
  have post := v.checked result installed
  dsimp only at post
  split at post
  next yes =>
    rcases V1.aborted post with failed|tail
    · exact .inl (failed.prev path)
    · exact .inr ⟨a,result,yes,path.trans tail⟩
  next no =>
    rcases V1.aborted post with failed|tail
    · exact .inl (failed.prev path)
    · have last := rejectTail (p := t.fail (resume (t.ticket p) a))
        (result.image_kept.trans installed) rfl bound
      exact .inl (last.prev (path.trans tail))

end FormalEVM.Stable.Transfer
