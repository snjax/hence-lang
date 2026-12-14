import FormalEVM.V1.Check

namespace FormalEVM.V1
open World World.Execution World.Calls
set_option maxRecDepth 12000

theorem Position.checked {pc ok} {xs : List Nat} {m : Bytes} {p : Process}
    (pos : Position pc) (installed : image p = code) (frame : p.cpu = ⟨pc+1,ok::xs,m⟩)
    (limit : xs.length ≤ 6) (size : m.length = 128) :
    Straight p 41 (next p 41
      ⟨Position.destination pc ok p.returnData.length (EVM.read 32 m),xs,m⟩ p.journal) := by
  let q := next p 6 ⟨pc+4,32::EVM.flag (ok = 0)::xs,m⟩ p.journal
  let r := next q 2 ⟨pc+5,p.returnData.length::32::EVM.flag (ok = 0)::xs,m⟩ p.journal
  have pq : Straight p 6 q := Straight.plain (by
    rw [installed,frame]; exact pos.status _ limit)
  have tag : opcode q = 0x3d := by
    change ((image p)[pc+4]?.getD 0).toNat = 0x3d
    rw [installed]; exact pos.sizeOp
  have qr : Straight q 2 r := Straight.single (step_returndatasize tag) (by decide)
    (by change xs.length+3 ≤ 1024; omega)
  have step : EVM.Path (image r) (Pure.input r.env) r.cpu 33
      ⟨Position.destination pc ok p.returnData.length (EVM.read 32 m),xs,m⟩ := by
    rw [show image r = code from installed]
    exact pos.response _ limit size
  have proof := (pq.trans qr).trans (Straight.plain step)
  simpa only [q,r,next,Nat.sub_sub] using proof

theorem Position.ok {pc : Nat} :
    Position.destination pc 1 32 (EVM.read 32 (EVM.write 32 1)) = pc+16 := by
  unfold destination
  rw [ite_eq_left (accept.mpr ⟨by decide,by decide,by rw [EVM.read_write]⟩)]

theorem Position.failed {pc len word : Nat} : Position.destination pc 0 len word = 58 := by
  unfold destination
  rw [ite_eq_right (fun h => (accept.mp h).1 rfl)]

private theorem length_written (a : Packet) (data : Bytes) :
    (EVM.put a.memory 0 (data.take 32)).length = 128 := by
  rw [EVM.put]
  split
  · exact a.memory_length
  · simp [EVM.slice]
    omega

private theorem true_result (a : Packet) :
    EVM.put a.memory 0 ((EVM.write 32 1).take 32) = EVM.write 32 1 ++ a.tail := by
  rw [List.take_of_length_le (Nat.le_of_eq (EVM.write_length 32 1))]
  have head : a.memory.drop 32 = a.tail := by
    simpa only [EVM.write_length,Packet.memory] using
      List.drop_left (l₁ := EVM.write 32 (Token.header a.method).selector) (l₂ := a.tail)
  have wrote : EVM.write 32 1 ≠ [] := by intro h; have eq := EVM.write_length 32 1; rw [h] at eq; contradiction
  simp [EVM.put,EVM.slice,wrote,head]

namespace Site
variable {c : Site} {p : Process} {a : Outcome} {keys : Token.Scope} {s : DSL.State}

theorem Result.image_kept (h : c.Result keys s p a) :
    image (resume (c.ticket p) a) = image p := by
  change (a.finish (p.journal.touch c.target)).ledger.code p.env.codeAt = image p
  unfold Attempt.finish
  split
  · rw [h.unchanged.1]; rfl
  · rfl

def ok (c : Site) (q : Process) :=
  next q 41 ⟨c.pc+16,c.rest,EVM.write 32 1 ++ c.packet.tail⟩ q.journal

def fail (c : Site) (q : Process) := next q 41 ⟨58,c.rest,q.cpu.memory⟩ q.journal

theorem Result.checked (h : c.Result keys s p a) (installed : image p = code)
    (pos : Position c.pc) (bound : c.rest.length ≤ 6) :
    let q := resume (c.ticket p) a
    Straight q 41 (if a.exit.success then c.ok q else c.fail q) := by
  let q := resume (c.ticket p) a
  have frame : q.cpu = ⟨c.pc+1,(if a.exit.success then 1 else 0)::c.rest,
      EVM.put c.packet.memory 0 ((data a.exit).take 32)⟩ := rfl
  have checked := pos.checked (h.image_kept.trans installed) frame bound (length_written _ _)
  change Straight q 41 (if a.exit.success then c.ok q else c.fail q)
  split
  next yes =>
    rw [show q.returnData = data a.exit from rfl] at checked
    rw [ite_eq_left yes,(h.success yes).data] at checked
    change Straight q 41 (next q 41
      ⟨Position.destination c.pc 1 (EVM.write 32 1).length
        (EVM.read 32 (EVM.put c.packet.memory 0 ((EVM.write 32 1).take 32))),c.rest,
        EVM.put c.packet.memory 0 ((EVM.write 32 1).take 32)⟩ q.journal) at checked
    rw [EVM.write_length,true_result] at checked
    have first : EVM.read 32 (EVM.write 32 1 ++ c.packet.tail) = EVM.read 32 (EVM.write 32 1) := rfl
    rw [first,Position.ok] at checked
    exact checked
  next no =>
    rw [ite_eq_right no,Position.failed] at checked
    exact checked

theorem checkRefused (installed : image p = code) (pos : Position c.pc)
    (bound : c.rest.length ≤ 6) :
    Straight (c.refused p) 41 (c.fail (c.refused p)) := by
  have frame : (c.refused p).cpu = ⟨c.pc+1,0::c.rest,c.packet.memory⟩ := rfl
  have proof := pos.checked (show image (c.refused p) = code from installed) frame bound
    c.packet.memory_length
  rw [Position.failed] at proof
  exact proof

end Site
end FormalEVM.V1
