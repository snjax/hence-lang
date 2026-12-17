import FormalEVM.IR.Auto.TextAudit
import FormalEVM.CurveLP.Text

namespace FormalEVM.TestTextAudit
open World World.Execution IR.Auto

-- Use the emitted certificate for arbitrary inputs. No address, holder,
-- successful reply or isolation condition is supplied by the caller.
example {s : DSL.State} {j : State} {f : Frame} {o : Outcome} {live : LP.Scope}
    (valid : CurveLP.textSource.valid s)
    (rep : CurveLP.textSource.rep live (project j f.owner) s)
    (native : Calls.precompile f.codeAt = false) (img : j.ledger.code f.codeAt = CurveLP.code)
    (accept : CurveLP.Accepts .set_name (Pure.input f)) (ran : run j f = some o) :
    CurveLP.textSource.Audit s j f o := by
  have cert := CurveLP.installedText
  unfold CurveLP.InstalledText at cert
  exact cert.audit valid rep native img accept ran

private def rename : Bytes := EVM.write 4 (CurveLP.selector .set_name) ++
  EVM.write 32 64 ++ EVM.write 32 64 ++ EVM.write 32 3 ++ [97,98,99]

private def check (issuer : Address) (peer : Bytes) (sender : Address)
    (gas : Nat := 200000) (depth : Nat := 0) (data : Bytes := rename)
    (ro : Bool := false) :=
  let j : State :=
    {ledger := {code := fun a => if a = 100 then CurveLP.code else if a = issuer then peer else []
                state := {current := fun a k => if a = 100 && k = 0 then issuer.val else 0}}
     depth}
  run j ⟨100,100,sender,0,data,gas,ro⟩

-- The authority calls back into the writer, then returns an ABI address.
private def nested : Bytes :=
  [0x5f,0x5f,0x5f,0x5f,0x60,100,0x5a,0xfa,0x50,0x60,50,0x5f,0x52,0x60,32,0x5f,0xf3]
private def callback (sender : Address) (ro expected : Bool) : Bool :=
  match check 101 nested sender (ro := ro) with
  | some o =>
    match o.observed with
    | [a,b] =>
      o.exit.success == expected && a.kind == .staticCall && a.frame.readOnly &&
      a.frame.owner == 101 && a.frame.sender == 100 && a.frame.value == 0 &&
      a.frame.data == Dynamic.payload CurveLP.textSource.owner &&
      Dynamic.agrees sender a.exit == (sender == 50) &&
      b.frame.sender == 101 && b.frame.readOnly && b.frame.owner == 100 && !b.exit.success
    | _ => false
  | _ => false

example : callback 50 false true && callback 51 false false && callback 50 true false := by
  native_decide

-- A self-query enters the LP and fails there. Malformed data, a short
-- budget or a depth refusal can stop before a native target is entered.
private def skipped (o : Option Outcome) : Bool :=
  o.any fun a => a.observed.isEmpty && !a.exit.success

example : (check 100 [] 50).any (fun o =>
    !o.exit.success && o.observed.length == 1 &&
    o.observed.all fun a => a.frame.owner == 100 && a.frame.readOnly && !a.exit.success) &&
    (check 1 [] 50).isNone && skipped (check 1 [] 50 1) &&
    skipped (check 1 [] 50 (data := rename.dropLast)) &&
    skipped (check 1 [] 50 (depth := 1024)) := by native_decide

end FormalEVM.TestTextAudit
