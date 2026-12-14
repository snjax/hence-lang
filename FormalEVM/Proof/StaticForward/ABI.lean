import FormalEVM.Proof.StaticForward.Run
import FormalEVM.DSL.StaticForward
import FormalEVM.Proof.OracleABI

namespace FormalEVM.Proof.StaticForward
open World World.Execution LibraryClient DSL.StaticForward
open OracleClient (decode encode wellFormed)
set_option maxRecDepth 9000
set_option maxHeartbeats 700000

def selector (s : Spec) := EVM.methodID s.signature.canonical
def ctx (s : Spec) (f : Frame) : DSL.Context :=
  {args := Surface.args s.signature (Pure.input f),sender := f.sender.val,static := f.readOnly}

variable {j : State} {s : Spec} {a : Address} {f : Frame}

private theorem fits (w : EVM.Bytes) : DSL.Ty.uint.fits (EVM.read 32 w) = true :=
  decide_eq_true (EVM.read_lt 32 _)

theorem args (s : Spec) (i : EVM.Input) :
    Args (Surface.args s.signature i) s.arity := by
  have step (n off) : Args (Surface.words i n off) n := by
    induction n generalizing off with
    | zero => simp [Args,Surface.words]
    | succ n ih =>
      have ⟨size,rest⟩ := ih (off+32)
      simpa [Args,Surface.words,size,fits] using rest
  simpa only [Surface.args,Spec.signature,List.length_replicate] using step s.arity 4

theorem unique (small : s.arity ≤ 7) (i : EVM.Input) :
    Surface.Single (s.contract a.val) i ↔ allowed (widths s.arity) (selector s) i := by
  have ok := DSL.StaticForward.accepts (s := s) (args s i)
  have size : s.signature.inputs.length = s.arity := by simp [Spec.signature]
  simp [Surface.Single,Surface.Decodes,Surface.Matches,Spec.contract,Spec.forward,
    DSL.Contract.abi,size,ok,selector,allowed,and_assoc,wireSize small]

private theorem pair (m n : Nat) (d : Bytes) :
    d.take m ++ (d.drop m).take n = d.take (m+n) := by
  rw [← List.take_append_drop m (d.take (m+n)),List.take_take,List.drop_take,
    Nat.min_eq_left (Nat.le_add_right ..), Nat.add_sub_cancel_left]

theorem wireBody (i : EVM.Input) (n off : Nat) (long : off+32*n ≤ i.data.length) :
    Wire.arguments (List.replicate n .uint) (Surface.words i n off) =
      some ((i.data.drop off).take (32*n)) := by
  induction n generalizing off with
  | zero => simp [Surface.words,Wire.arguments]
  | succ n ih =>
    have hd : 32 ≤ (i.data.drop off).length := by rw [List.length_drop]; omega
    have tail := ih (off+32) (by omega)
    simp [Wire.arguments,Surface.words,List.replicate_succ,Wire.pack,tail,fits,EVM.writeRead hd]
    rw [←List.drop_drop,pair,show 32*(n+1) = 32+32*n by omega]

theorem dispatch (small : s.arity ≤ 7)
    (hit : allowed (widths s.arity) (selector s) (Pure.input f)) :
    let t := remote s.arity a j f
    Wire.frame Wire.ethereum (s.imported a.val) (ctx s f) f t.child.gas = some t.child := by
  have long := hit.1.2
  rw [wireSize small] at long
  have packed : Wire.arguments s.signature.inputs (ctx s f).args =
      some (((Pure.input f).data.drop 4).take (32*s.arity)) := by
    simpa only [ctx,Surface.args,Spec.signature,List.length_replicate] using
      wireBody (Pure.input f) s.arity 4 long
  have arg := DSL.StaticForward.wire (s := s) (c := ctx s f) (args s _)
  have echo : EVM.write 4 (Wire.ethereum s.signature.canonical).val =
      (Pure.input f).data.take 4 := by
    change EVM.write 4 (selector s) = _
    rw [←hit.2,EVM.writeRead (by omega)]
  have req : Wire.request Wire.ethereum (s.imported a.val) (ctx s f) =
      some ⟨a,f.data.take (4+32*s.arity),.staticCall⟩ := by
    simp [Wire.request,Spec.imported,DSL.Expr.eval,a.isLt,arg,packed,Wire.pack,echo,pair]
    exact ⟨rfl,by simp [Spec.signature]⟩
  dsimp only
  rw [Wire.frame,req]
  rfl

theorem observation (valid : (s.contract a.val).valid = true) (b : Outcome) :
    let r := decode b.exit
    let d := s.outcome a.val (ctx s f).args r
    let out := afterChild s.arity a j f b
    (s.contract a.val).admits s.method (ctx s f) [r] d DSL.empty ∧
    (out.exit = .exception ∨ out.exit = encode d.result) := by
  refine ⟨(admits (c := ctx s f) valid (decide_eq_true a.isLt) (decide_eq_true f.sender.isLt)
    (args s _) (wellFormed b.exit) _ _).mpr ⟨rfl,rfl⟩,?_⟩
  let unary : DSL.Forward.Spec := ⟨s.name,s.method,s.target,none⟩
  have same : (s.outcome a.val (ctx s f).args (decode b.exit)).result =
      (unary.outcome a.val 0 0 (decode b.exit)).result := by
    cases decode b.exit <;> rfl
  rw [same]
  exact OracleClient.exit unary a j _ _ b.exit _ _ _

end FormalEVM.Proof.StaticForward
