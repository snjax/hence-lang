import FormalEVM.DSL.Examples.Token
import FormalEVM.DSL.Conservation
import FormalEVM.DSL.Pure

namespace FormalEVM.DSL.Examples.Token

def supply : Nat := 10^24

def bal (owner : Nat) : Key := .field "balance" owner

theorem valid : Token.valid = true := by decide +kernel

theorem invariant_iff {s : State} :
    Token.invariant s ↔ FieldTotal s "balance" supply := by
  simp [Contract.invariant, Token, Invariant.holdsAt, Expr.eval, supply]

def sendMethod : Method := (Token.method "transfer").getD Token.initializer

theorem send_lookup : Token.method "transfer" = some sendMethod := by rfl

def sendContext (s : State) (src dst value : Nat) (isStatic : Bool) : Context :=
  {args := [dst,value], sender := src, read := s, static := isStatic}

def sendPlan (s : State) (src dst value : Nat) (isStatic : Bool) : Plan :=
  if src = 0 then {result := .failure (.typed "ERC20InvalidSender" [src])}
  else if dst = 0 then {result := .failure (.typed "ERC20InvalidReceiver" [dst])}
  else if ¬value ≤ s (bal src) then
    {result := .failure (.typed "ERC20InsufficientBalance" [src,s (bal src),value])}
  else if isStatic then {result := .failure .staticViolation}
  else {result := .success 1, trace := [.log "Transfer" [src,dst,value]],
        updates := [.unknown (bal src), .credit (bal dst) value]}

variable {s : State} {src dst value : Nat} {isStatic : Bool}

set_option maxHeartbeats 2000000 in
theorem send_execute (pre : Token.invariant s) (sender : src < 2^160)
    (receiver : dst < 2^160) (fits : value < 2^256) :
    sendMethod.execute (sendContext s src dst value isStatic) [] =
      some (sendPlan s src dst value isStatic) := by
  have fund : s (.field "balance" src) < 2^256 :=
    Nat.lt_of_le_of_lt ((invariant_iff.mp pre).bound src) (by decide)
  simp [sendMethod,Contract.method,Token,sendContext,Method.execute,Signature.accepts,Ty.fits,
    receiver,fits,List.foldlM,Frame.step,Frame.apply,enabled,Expr.eval,Failure.fromNotice,
    wireArgs,Expr.output,sendPlan,bal,sender,fund]
  by_cases srcZero : src = 0
  · simp [srcZero, Frame.fail, Frame.close]
  by_cases dstZero : dst = 0
  · simp [srcZero,dstZero,Frame.fail,Frame.close]
  by_cases enough : value ≤ s (.field "balance" src)
  · cases isStatic <;>
      simp [srcZero,dstZero,enough,Frame.fail,Frame.close,Expr.key,Expr.eval,
        Change.update,Method.outputValue,Expr.output,Ty.fits,underfunded,
        Equation.underfunded,equation,Update.target]
    by_cases alias : src = dst
    · subst dst
      simp [Nat.not_lt_of_ge enough]
    · simp [Nat.not_lt_of_ge enough,alias,Ne.symm alias]
  · simp [srcZero,dstZero,enough,Frame.fail,Frame.close]

def sendNext (s : State) (src dst value : Nat) (isStatic : Bool) : State :=
  if src ≠ 0 ∧ dst ≠ 0 ∧ value ≤ s (bal src) ∧ isStatic = false then
    move s (bal src) (bal dst) value
  else s

theorem send_realizes_iff {next : State} (pre : Token.invariant s) :
    (sendPlan s src dst value isStatic).realizes Token s next ↔
    next = sendNext s src dst value isStatic := by
  unfold sendPlan sendNext
  split
  · simp [*,Plan.realizes,eq_comm]
  split
  · simp [*,Plan.realizes,eq_comm]
  split
  · simp [*,Plan.realizes,eq_comm]
  split
  · simp [*,Plan.realizes,eq_comm]
  · simp only [Plan.realizes, invariant_iff, bal]
    rw [(invariant_iff.mp pre).transfer_iff]
    simp_all [bal]

/-- Exact decoded-call result, including sender precedence, receiver, coverage,
    static restrictions, the log, the public result and every untouched key. -/
theorem transfer_iff {out : Outcome} {next : State}
    (pre : Token.invariant s) (sender : src < 2^160)
    (receiver : dst < 2^160) (fits : value < 2^256) :
    Token.admits "transfer" (sendContext s src dst value isStatic) [] out next ↔
    out = (sendPlan s src dst value isStatic).toOutcome ∧
    next = sendNext s src dst value isStatic := by
  have wire : Ty.address.fits src = true := by simp [Ty.fits,sender]
  unfold Contract.admits
  rw [send_lookup]
  simp only [valid,send_execute pre sender receiver fits,Option.some.injEq]
  simp [send_realizes_iff pre,sendContext,wire,pre]

theorem transfer_exists (pre : Token.invariant s) (sender : src < 2^160)
    (receiver : dst < 2^160) (fits : value < 2^256) (isStatic : Bool) :
    ∃ out next, Token.admits "transfer" (sendContext s src dst value isStatic) [] out next :=
  ⟨_,_,(transfer_iff pre sender receiver fits).mpr ⟨rfl,rfl⟩⟩

def deployPlan (creator : Nat) : Plan :=
  if creator = 0 then {result := .failure (.typed "ERC20InvalidReceiver" [0])}
  else {result := .success 0, trace := [.log "Transfer" [0,creator,supply]],
        updates := [.assign (bal creator) supply]}

def deployed (creator : Nat) : State :=
  if creator = 0 then empty else replace empty (bal creator) supply

theorem deploy_execute {creator : Nat} (sender : creator < 2^160) :
    Token.initializer.execute {sender := creator} [] = some (deployPlan creator) := by
  by_cases zero : creator = 0
  · subst creator; rfl
  simp [Contract.initializer,Token,Method.execute,Signature.accepts,Ty.fits,
    List.foldlM,Frame.step,Frame.apply,enabled,Expr.eval,wireArgs,Expr.output,
    deployPlan,bal,sender,zero,Frame.close,Expr.key,Change.update,Method.outputValue,
    underfunded,Equation.underfunded,equation,Update.target,supply]

theorem one_assignment_iff {s next : State} {k : Key} {n : Nat} :
    Equations [.assign k n] s next ↔ next = replace s k n := by
  constructor
  · intro h
    funext j
    by_cases eq : k = j
    · subst j
      simpa [equation,Equation.holds,replace,Update.target] using h k
    · simpa [equation,Equation.holds,replace,Update.target,eq] using h j
  · rintro rfl j
    by_cases eq : k = j <;> simp [equation,Equation.holds,replace,Update.target,eq]

theorem deploy_iff {creator : Nat} {out : Outcome} {next : State} (sender : creator < 2^160) :
    Token.initializes creator [] out next ↔
    out = (deployPlan creator).toOutcome ∧ next = deployed creator := by
  have wire : Ty.address.fits creator = true := by simp [Ty.fits,sender]
  simp [Contract.initializes,valid,wire,deploy_execute sender]
  by_cases zero : creator = 0
  · simp [zero,deployPlan,deployed,Plan.realizes,eq_comm]
  simp [zero,deployPlan,deployed,Plan.realizes,one_assignment_iff,invariant_iff]
  have post : FieldTotal (replace empty (bal creator) supply) "balance" supply :=
    FieldTotal.deploy creator "balance" supply
  grind

end FormalEVM.DSL.Examples.Token
