import FormalEVM.Liquidity.Execution
import FormalEVM.Liquidity.Denial

namespace FormalEVM.Liquidity
open World World.Execution DSL.Examples.Liquidity
set_option maxRecDepth 12000

variable {k : Scopes} {z : System} {j : State} {f : Frame} {m : Method}

theorem Job.checked (t : Job) (h : Linked k j z) (loc : AtPool f)
    (scope : Tracked k f.sender.val) (free : Free j f) (dec : Decodes t.api (Pure.input f)) :
    WriteSpec t k z j f := by
  by_cases ok : t.allowed f z.pool
  · cases rw : f.readOnly with
    | false =>
      exact .execute ok rw (t.allGas h loc scope free dec ok)
        (fun room => t.sufficient h loc scope free dec ok rw room)
    | true => exact .readonly ok rw (Job.readonly h.bounds loc ok rw) (Job.runStatic h loc free dec ok rw)
  · exact .denied ok (Job.denied h.bounds loc ok) (Job.runDenied h loc free dec ok)

theorem respond (h : Linked k j z) (loc : AtPool f) (scope : Tracked k f.sender.val)
    (free : Free j f) (dec : Decodes m (Pure.input f)) : Response k z j f m := by
  have read : ∀ q : View.Query, Decodes q.method (Pure.input f) → Response k z j f q.method :=
    fun q yes => .read q (View.certified loc.native (h.image loc) free h.bounds (h.rep loc) yes)
  have write : ∀ t : Job, Decodes t.api (Pure.input f) → Response k z j f t.api :=
    fun t yes => .write t (t.checked h loc scope free yes)
  cases m with
  | seed => exact write .seed dec
  | provide => exact write .provide dec
  | remove => exact write .remove dec
  | transfer => exact .units (units h loc free dec)
  | reservesA => exact read .a dec
  | reservesB => exact read .b dec
  | totalShares => exact read .shares dec
  | balanceOf => exact read .units dec
  | swapA => exact write (.trade .aToB false) dec
  | swapB => exact write (.trade .bToA false) dec
  | buyB => exact write (.trade .aToB true) dec
  | buyA => exact write (.trade .bToA true) dec

theorem certified : Implements code := by
  constructor
  · intro j f loc installed bad
    exact rejected loc.native (by rw [loc.target]; exact installed) bad
  · exact fun _ _ _ => unambiguous
  · intro k z j f m loc pool left right rep ra rb valid
    exact respond ⟨pool,left,right,rep,ra,rb,valid⟩ loc

end FormalEVM.Liquidity
