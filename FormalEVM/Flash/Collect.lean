import FormalEVM.Flash.Response
import FormalEVM.V1.Order

namespace FormalEVM.Flash.Repay
open World World.Execution World.Calls
set_option maxRecDepth 12000
set_option maxHeartbeats 650000

def route (f : Frame) : V1.Site :=
  ⟨142,30,⟨true,f.sender,256,arg (Pure.input f) 4,0⟩,[]⟩

def prepare (j : State) (f : Frame) : Process :=
  { env := {f with gas := f.gas-102-82-100-65-2},cpu := (route f).gasFrame,
    journal := writeTransient j f.owner 0 closed }

variable {j : State} {f : Frame} {k : Token.Scope} {s : DSL.State}
  {p : Process} {a : Outcome}

theorem packet (installed : j.ledger.code f.codeAt = code)
    (ok : Allowed (phaseWord j f) f .repay) :
    Straight (start j f) 351 ((route f).atCall (prepare j f)) := by
  let p := beginBody j f .repay
  let q := next p 65 (route f).gasFrame p.journal
  have a : Straight (start j f) 284 p := enter installed ok
  have b : Straight p 65 q := Straight.unchanged (by
    rw [show image p = code from installed]
    have body := Block.collect (Pure.input p.env) (context p.journal p.env)
      (project p.journal p.env.owner)
    rw [show EVM.read 4 (code.drop 109) = (Token.header .transferFrom).selector by
      decide +kernel, List.append_assoc] at body
    exact body)
  have op : opcode q = 0x5a := by
    rw [opcode,show image q = code from installed]; rfl
  have c : Straight q 2 ((route f).atCall (prepare j f)) :=
    .single (step_gas op) (by decide) (by change 7 ≤ 1024; decide)
  exact (a.trans b).trans c

private theorem size (m : Bytes) :
    32 ≤ (EVM.put (route f).packet.memory 0 (m.take 32)).length := by
  rw [EVM.put]
  split
  · simp
  · simp [EVM.slice]; omega

private theorem copied (f : Frame) :
    EVM.put (route f).packet.memory 0 ((EVM.write 32 1).take 32) =
      EVM.write 32 1 ++ (route f).packet.tail := by
  rw [List.take_of_length_le (Nat.le_of_eq (EVM.write_length 32 1))]
  change (EVM.write 32 1 ++ (route f).packet.tail) = _
  rfl

theorem response (installed : image p = code)
    (info : (route f).Result k s p a) :
    let q := resume ((route f).ticket p) a
    Straight q 41 (if a.exit.success then (route f).ok q
      else next q 41 ⟨72,[],q.cpu.memory⟩ q.journal) := by
  let q := resume ((route f).ticket p) a
  have frame : q.cpu = ⟨Site.collect.pc+1,[if a.exit.success then 1 else 0],
      EVM.put (route f).packet.memory 0 ((data a.exit).take 32)⟩ := rfl
  have check := Site.inspect .collect (info.image_kept.trans installed) frame (size _)
  change Straight q 41 (if a.exit.success then (route f).ok q
    else next q 41 ⟨72,[],q.cpu.memory⟩ q.journal)
  split
  next yes =>
    rw [show q.returnData = data a.exit from rfl,ite_eq_left yes,(info.success yes).data] at check
    change Straight q 41 (next q 41
       ⟨if Site.collect.Valid 1 (EVM.write 32 1).length
         (EVM.put (route f).packet.memory 0 ((EVM.write 32 1).take 32))
        then Site.collect.after else 72,[],
        EVM.put (route f).packet.memory 0 ((EVM.write 32 1).take 32)⟩ q.journal) at check
    rw [EVM.write_length,copied,ite_eq_left ⟨by decide,by decide,
      fun _ => Wire.read_word 1 (by decide) _⟩] at check
    exact check
  next no =>
    rw [ite_eq_right no,ite_eq_right (fun h => h.1 rfl)] at check
    exact check

theorem collect (installed : image p = code) (cert : (route f).Enabled k s p) :
    V1.Abort ((route f).atCall p) ∨
    ∃ a, (route f).Result k s p a ∧ a.exit.success = true ∧
      Path ((route f).atCall p) ((route f).after p a) := by
  have op : opcode ((route f).atCall p) = 0xf1 := by
    rw [opcode,show image ((route f).atCall p) = code from installed]; rfl
  by_cases low : p.env.gas < (route f).fee p
  · exact .inl (.exception (V1.Site.unaffordable op low))
  have paid := Nat.le_of_not_gt low
  by_cases deep : p.journal.depth+1 > 1024
  · refine .inl (V1.Abort.prev ?_ (V1.Site.too_deep op paid deep))
    let q := (route f).refused p
    have h := Site.inspect .collect (show image q = code from installed)
      (show q.cpu = ⟨Site.collect.pc+1,[0],(route f).packet.memory⟩ from rfl)
      (by simp)
    rw [ite_eq_right (fun valid => valid.1 rfl)] at h
    rcases V1.aborted h with abort|path
    · exact abort
    · exact (revertEmpty (p := next q 41 ⟨72,[],(route f).packet.memory⟩ q.journal)
        installed rfl).prev path
  obtain ⟨a,info,path⟩ := V1.Site.executed op paid (by omega) cert
  rcases V1.aborted (response installed info) with abort|nextPath
  · exact .inl (abort.prev path)
  split at nextPath
  next yes => exact .inr ⟨a,info,yes,path.trans nextPath⟩
  next no =>
    let q := resume ((route f).ticket p) a
    have stop := revertEmpty (p := next q 41 ⟨72,[],q.cpu.memory⟩ q.journal)
      (info.image_kept.trans installed) rfl
    exact .inl (stop.prev (path.trans nextPath))

end FormalEVM.Flash.Repay
