import FormalEVM.IR.Auto.Batch.ProjectTemplate

/-! Two instances of the same bytecode with different creators, plus a
    client deployed from index zero. Only constructor inputs enter the replay. -/
namespace TestProjectSymbolic
open FormalEVM DSL.Fixed IR.Auto.Batch ProjectReplay ProjectSymbolic
open World World.Execution

private def code := EVM.write 8 0x6024356004355500
private def image (rt : EVM.Bytes) : EVM.Bytes × EVM.Bytes :=
  ([0x60,rt.length.toUInt8,0x60,0x0a,0x5f,0x39,0x60,rt.length.toUInt8,0x5f,0xf3] ++ rt,rt)
private def images : Images := [image code, image code]
private def deploy (index : Nat) (sender addr : Address) (now : Fin EVM.modulus) : Deploy :=
  let d : Deploy := {index, sender, addr, data := [], gas := 100000, paid := 0, now, post := {}}
  match Creation.run (image code).1 d.request with
  | .created _ state paid => {d with post := state, paid}
  | _ => d
private def c := deploy 0 101 202 20
private def p := deploy 1 101 303 10
private def q := deploy 1 207 505 12
private def ps := [p,q]
private def live (ps : List Deploy) (c : Deploy) :=
  ProjectNetwork.available images (roles ps) (history images ps c)
#guard live ps c
#guard live [] c
#guard !live [p,p] c
#guard !live [{p with index := 0},q] c
#guard !live [p,{q with paid := q.paid + 1}] c
#guard !live [p,{q with sender := 303}] c
#guard !live [p,{q with addr := 202}] c
#guard !live ps {c with sender := 303}
#guard !live ps {c with addr := 2}
#guard Bootstrap.starts 1 505 (history images ps c)
#guard Bootstrap.starts 1 303 (history images ps c)
#guard !Bootstrap.starts 1 202 (history images ps c)
#guard Bootstrap.before 303 (history images ps c) == []
private def ctor := boot [] (fun _ => .done [303,505])
#guard ProjectReplay.binds ctor id (roles ps) (history images ps c)
#guard !ProjectReplay.binds ctor id (roles [q,p]) (history images ps c)
#guard !ProjectReplay.binds ctor id [(2,303),(1,505)] (history images ps c)

#print axioms ProjectSymbolic.binds
#print axioms ProjectSymbolic.available
#print axioms ProjectSymbolic.starts
#print axioms ProjectSymbolic.before_empty
#print axioms ProjectSymbolic.family
end TestProjectSymbolic
