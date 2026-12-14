import FormalEVM.DSL.CurveLP.Metadata

namespace FormalEVM.DSL.CurveLP
open Bounded (Bytes number number_lt)

def initArgs (x y : Bytes) (d q : Nat) := renameArgs x y ++ [d,q,10^d]

def seed (caller : Nat) (x y : Bytes) (d n : Nat) : Assignments :=
  metadata x y ++ [(.scalar "precision",d),(.scalar "issuer",caller),
    (.field "units" caller,n),(.scalar "shares",n)]

def WellFormed (x y : Bytes) (d q : Nat) :=
  x.length ≤ 64 ∧ y.length ≤ 32 ∧ d ≤ 77 ∧ q < 2^256

instance (x y : Bytes) (d q : Nat) : Decidable (WellFormed x y d q) := by
  unfold WellFormed
  infer_instance

def Adequate (x y : Bytes) (d q : Nat) :=
  WellFormed x y d q ∧ q * 10^d < 2^256

instance (x y : Bytes) (d q : Nat) : Decidable (Adequate x y d q) := by
  unfold Adequate
  infer_instance

def genesis (caller n : Nat) : Outcome := ⟨.success 0,[.log "Transfer" [0,caller,n]]⟩

def bootResult (caller : Nat) (x y : Bytes) (d q : Nat) : Outcome × State :=
  if Adequate x y d q then (genesis caller (q * 10^d),initial caller x y d q)
  else LP.failed .empty empty

variable {caller d q : Nat} {x y : Bytes} {out : Outcome} {t : State}

theorem boot_args (x y : Bytes) (d q : Nat) :
    boot.args [.text x,.text y,.scalar d,.scalar q] =
    if WellFormed x y d q then some (initArgs x y d q) else none := by
  have fit : d ≤ 77 → d < 2^256 := fun h => Nat.lt_of_le_of_lt h (by decide)
  simp [WellFormed,boot,Bounded.Action.args,Bounded.lower,Bounded.Input.lower,Bounded.Field.words,
    initArgs,renameArgs,guard]
  by_cases hx : x.length ≤ 64
  case neg => simp [hx]
  by_cases hy : y.length ≤ 32
  case neg => simp [hy]
  by_cases word : q < 2^256
  case neg => simp [word]
  by_cases hd : d ≤ 77
  · simp [hx,hy,hd,word,fit hd]
  · by_cases hdw : d < 2^256 <;> simp [hx,hy,hd,word,hdw] <;> rfl

theorem scale_lt (h : d ≤ 77) : 10^d < 2^256 :=
  Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) h) (by decide)

theorem boot_accepts (ok : WellFormed x y d q) :
    boot.method.toSignature.accepts (initArgs x y d q) = true := by
  obtain ⟨name,symbol,digits,word⟩ := ok
  have bound (bs : Bytes) : number 32 bs < 2^256 := number_lt 32 bs
  simp [initArgs,renameArgs,boot,Signature.accepts,Ty.fits,List.replicate_succ,bound,
    Nat.lt_of_le_of_lt name (show 64 < 2^256 by decide),
    Nat.lt_of_le_of_lt symbol (show 32 < 2^256 by decide),word,scale_lt digits,
    Nat.lt_of_le_of_lt digits (show 77 < 2^256 by decide)]

theorem seed_eq (sender : caller < 2^160) (ok : Adequate x y d q) :
    (Equations (seed caller x y d (q * 10^d)).writes empty t ∧ program.creation.invariant t) ↔
      t = initial caller x y d q := by
  obtain ⟨⟨hx,hy,hd,_⟩,fits⟩ := ok
  rw [Assignments.equivalent _ (by simp [seed,metadata])]
  have h : initial caller x y d q = (seed caller x y d (q * 10^d)).apply empty := by
    let s := appoint (replace (relabel empty x y) (.scalar "precision") d) caller
    change LP.mint s caller _ = _
    have units : LP.balance s caller = 0 := rfl
    have supply : LP.supply s = 0 := rfl
    simp only [LP.mint,units,supply,Nat.zero_add]
    rfl
  rw [←h]
  exact ⟨And.left,by rintro rfl; exact ⟨rfl,(Valid.initial sender hx hy hd fits).pre⟩⟩

set_option maxHeartbeats 2000000
set_option maxRecDepth 14000

theorem initializes_iff (sender : caller < 2^160) :
    program.initializes caller [.text x,.text y,.scalar d,.scalar q] out t ↔
    (out,t) = bootResult caller x y d q := by
  have lookup : program.creation.method "constructor" = some boot.method := rfl
  have zero : program.creation.invariant empty :=
    invariant_iff.mpr ⟨by change 0 < _; decide,LP.invariant_iff.mpr LP.Valid.empty.issued⟩
  unfold Bounded.Program.initializes bootResult Adequate
  rw [show program.constructor = boot from rfl, boot_args]
  by_cases ok : WellFormed x y d q
  case neg => simp [ok,LP.failed]
  simp only [ok,ite_true,true_and,Contract.admits,boot_valid,zero,lookup,Ty.fits,sender,
    decide_true,Method.execute,boot_accepts ok]
  simp [boot,labels,title,ticker,Bounded.Field.assign,Bounded.Field.keys,List.range_succ,
    List.zipWith,List.foldlM,Frame.step,Frame.apply,enabled,Expr.eval,initArgs,renameArgs,
    Failure.fromNotice]
  by_cases fits : q * 10^d < 2^256
  case neg => simp [fits,Frame.fail,Frame.close,Plan.realizes,LP.failed] <;> simp [eq_comm]
  have funded := Assignments.funded (seed caller x y d (q * 10^d)) empty
  have eq := seed_eq (t := t) sender (show Adequate x y d q from ⟨ok,fits⟩)
  simp [Assignments.writes,seed,metadata] at eq funded
  simp [fits,sender,enabled,Frame.close,Plan.realizes,Expr.key,Change.update,Expr.eval,wireArgs,LP.log,
    Expr.output,Ty.fits,Method.outputValue,eq,funded,genesis]

end FormalEVM.DSL.CurveLP
