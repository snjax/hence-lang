import FormalEVM.Token.ExternalBool
import FormalEVM.World.CodeReceipts

namespace FormalEVM.World.Execution.Coverage.Receipts
variable {j : State} {f : Frame} {a : Outcome}

/-- A certificate on the nested machine proves existence as well as conformance.
    Its domain includes the binding to the installed bytes. -/
theorem of_certified {domain : Domain State} {image : Bytes} {spec : Rule State Observation}
    (cert : Certified machine domain image spec) (ready : domain j f) :
    Receipts j f (spec j f) := by
  obtain ⟨b,done⟩ := cert.total j f ready
  exact of_spec ⟨b,done.2,cert.conforms j f b ready done⟩

/-- The enclosing execution may drive the child with a different fuel bound. -/
theorem executed {post : Outcome → Prop} (h : Receipts j f post) (ran : Executed j f a) :
    post a := by
  obtain ⟨_,done,ok⟩ := h.verified
  exact (ran.eq_of_run done).symm ▸ ok

end FormalEVM.World.Execution.Coverage.Receipts

namespace FormalEVM.IR.Auto.TokenReceipts
open World World.Execution World.Execution.Coverage
open DSL.Examples.Token (Reachable)

variable {keys : Token.Scope} {s : DSL.State} {j k : State} {f g : Frame} {a : Outcome}

private local instance (m : Token.Method) (i : EVM.Input) : Decidable (Token.Decodes m i) := by
  unfold Token.Decodes
  infer_instance

/-- A bucket gives a candidate only. Recheck the full ABI for the actual
    bytes and call value, including the selector, length and address padding. -/
def decode (f : Frame) : Option Token.Method :=
  let i := Pure.input f
  (Token.bucket (Token.slot (Token.sig i))).bind fun m =>
    if Token.Decodes m i then some m else none

theorem decode_eq_some {m : Token.Method} :
    decode f = some m ↔ Token.Decodes m (Pure.input f) := by
  simp only [decode]
  constructor
  · intro h
    cases found : Token.bucket (Token.slot (Token.sig (Pure.input f))) with
    | none => rw [found] at h; contradiction
    | some n =>
      rw [found] at h
      simp only [Option.bind_some] at h
      split at h
      · cases h; assumption
      · contradiction
  · intro ok
    simp only [Token.selected ok.1,Option.bind_some,ite_eq_left ok]

theorem decode_eq_none :
    decode f = none ↔ ∀ m, ¬Token.Decodes m (Pure.input f) := by
  simp only [← decode_eq_some]
  cases decode f <;> simp

/-- Malformed input needs no representation or aliasing premise. The cost
    determines whether the frame reverts with empty data or exhausts gas. -/
theorem rejected (node : Descendant j f k g) (img : j.ledger.code g.codeAt = Token.code)
    (native : Calls.precompile g.codeAt = false) (bad : decode g = none) :
    ∃ cost, run k g = some (Pure.expected ⟨cost,true,[]⟩ k g.gas) := by
  obtain ⟨cost,body⟩ := Token.malformed (Pure.input g) (decode_eq_none.mp bad)
  refine ⟨cost,(of_storage native (out := ((EVM.Bill.mk cost true []).settle g.gas,
    project k g.owner)) ?_ ?_).1⟩
  · unfold localRun
    rw [node.images,img,body]
  · simp only [observe,patch_project,Pure.observe_settle]

/-- These obligations concern the actual storage owner, not the code address.
    Only a method that decodes can require keys or separation. -/
structure Inputs (keys : Token.Scope) (s : DSL.State) (j : State) (f : Frame) : Prop where
  valid : Reachable s
  rep : Token.Represents keys (project j f.owner) s
  covers : ∀ m, Token.Decodes m (Pure.input f) →
    Token.Covers keys (Pure.input f) (context j f) m

theorem Inputs.of_decode {m : Token.Method} (ok : decode f = some m)
    (valid : Reachable s) (rep : Token.Represents keys (project j f.owner) s)
    (scope : Token.Covers keys (Pure.input f) (context j f) m) : Inputs keys s j f :=
  ⟨valid, rep, fun _ actual => Token.unambiguous (decode_eq_some.mp ok) actual ▸ scope⟩

/-- Keep the profile's gas, rollback and isolation guarantees. The exact
    implementation also fixes the metadata values, unlike a profile alone. -/
structure Post (keys : Token.Scope) (s : DSL.State) (j : State) (f : Frame) (a : Outcome) : Prop
    extends Token.External.Summary keys s j f a where
  exactHistory : ∃ t, Token.Explains (j.ledger.code f.codeAt) keys (Token.External.message j f)
      (project j f.owner) s t ∧ Reachable t ∧ Token.Represents keys (project a.pending f.owner) t

private theorem projected {out : EVM.Storage.Outcome}
    (h : observe j f.owner out = some a) : project a.pending f.owner = out.2 := by
  unfold observe at h
  cases result : out.1 <;> rw [result] at h <;> cases h <;> exact project_patch ..

theorem strengthen (spec : Token.Implements (j.ledger.code f.codeAt))
    (input : Inputs keys s j f) (summary : Token.External.Summary keys s j f a) :
    Post keys s j f a := by
  have exactStep : ∃ t, Token.Explains (j.ledger.code f.codeAt) keys (Token.External.message j f)
      (project j f.owner) s t := by
    rcases spec keys (Pure.input f) (context j f) (project j f.owner) s
        input.valid f.sender.isLt input.rep input.covers with
      ⟨bad,path⟩ | ⟨m,ok,only,out,t,logic,receipt⟩
    · exact ⟨_,.rejected bad path⟩
    · exact ⟨_,.decoded ok only logic receipt⟩
  obtain ⟨t,step⟩ := exactStep
  obtain ⟨_,valid,rep⟩ := step.preserves input.valid input.rep
  refine ⟨summary,t,step,valid,?_⟩
  rw [projected summary.physical]
  exact rep

/-- Any reached frame, including through intermediaries and delegation. The
    initial code map is enough. No ancestor needs a termination hypothesis. -/
theorem descendant (node : Descendant j f k g) (img : j.ledger.code g.codeAt = Token.code)
    (native : Calls.precompile g.codeAt = false) (input : Inputs keys s k g) :
    Receipts k g (Post keys s k g) := by
  have installed : k.ledger.code g.codeAt = Token.code := by rw [node.images,img]
  have ready : Token.External.Ready keys s k g :=
    ⟨native,installed,input.valid,input.rep,input.covers⟩
  obtain ⟨a,done,summary⟩ :=
    (Receipts.of_certified (Token.External.certificate keys s) ready).verified
  exact .of_spec ⟨a,done,strengthen (installed.symm ▸ Token.certified) input summary⟩

theorem executed (ran : Executed j f a) (img : j.ledger.code f.codeAt = Token.code)
    (input : Inputs keys s j f) : Post keys s j f a :=
  (descendant .root img ran.supported input).executed ran

end FormalEVM.IR.Auto.TokenReceipts
