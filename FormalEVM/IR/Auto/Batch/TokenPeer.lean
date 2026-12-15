import FormalEVM.IR.Auto.Batch.GetterValues
import FormalEVM.Token.ExternalBool
import FormalEVM.Token.Deployment

/-! Adapter between static-product requests and the certified token's DSL.
The client may use any subset of the word queries and boolean actions.
The catalog match compares the whole ABI, including result and mutability. -/
namespace FormalEVM.IR.Auto.Batch.TokenPeer
open EVM DSL.Fixed Surface FrameProof World.Execution
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

def entries : List Token.Method :=
  [.balanceOf, .allowance, .totalSupply, .transfer, .transferFrom, .approve]

def atom : DSL.Ty → Atom
  | .address => .address
  | .bool => .bool
  | _ => .uint

def interface (m : Token.Method) : Header :=
  let sig := (Token.method m).toSignature
  ⟨sig.name, sig.inputs.map (fun t => .scalar (atom t)),
    [.scalar (atom sig.output)], sig.mutability == .view⟩

def supports (hs : List Header) : Bool :=
  hs.all fun h => decide (h ∈ entries.map interface)

private theorem conform (m : Token.Method) (mem : m ∈ entries) :
    (interface m).canonical = (Token.method m).toSignature.canonical ∧
    (interface m).layout.length = (Token.method m).inputs.length ∧
    ((interface m).view = false → (Token.method m).output = .bool) ∧
    (∀ i, params (interface m) i = Token.arguments m i) ∧
    (∀ xs, (interface m).accepts xs = true → (Token.method m).toSignature.accepts xs = true) := by
  cases m <;> try (simp [entries] at mem)
  all_goals
    refine ⟨rfl,rfl,by decide +kernel,fun _ => rfl, ?_⟩
    intro xs
    match xs with
    | [] | [_] | [_,_] | [_,_,_] | _::_::_::_::_ =>
      simp [interface, Token.method, Token.header, DSL.Examples.Token, atom, Header.accepts,
        Header.layout, Field.layout, DSL.Fixed.accepts, Atom.accepts, DSL.Signature.accepts, DSL.Ty.fits]

variable {images : Remote.Images} {caller : World.Address} {req : Request}
  {j : State} {f : World.Frame} {hs : List Header} {m : Token.Method}

theorem decode (mem : m ∈ entries) (abi : req.method = interface m)
    (child : Remote.Child images caller req j f) (valid : req.method.accepts req.args = true) :
    Token.Decodes m (World.Pure.input f) ∧ Token.arguments m (World.Pure.input f) = req.args := by
  obtain ⟨sig,len,_,words,accepted⟩ := conform m mem
  have args := Local.childParams child valid
  rw [abi] at args valid
  have size := congrArg List.length args
  rw [params,List.length_map,List.length_range,len] at size
  rw [words] at args
  refine ⟨⟨⟨child.zero,?_,?_⟩,args.symm ▸ accepted _ valid⟩,args⟩
  · simp only [World.Pure.input,child.abi,Remote.calldata,List.length_append,write_length,
      payload_size,size,Nat.le_refl]
  · simp only [Token.sig,World.Pure.input,child.abi,Remote.calldata,Proof.Inline.read_prefix,
      read_write,abi,sig]
    exact Nat.mod_eq_of_lt (methodID_lt _)

/-- Only the logical reading of state needs a representation witness.
The catalog separately discharges support at arbitrary storage and gas. -/
def Effects (hs : List Header) (rt : Bytes) : Prop :=
  ∀ h ∈ hs, ∃ m ∈ entries, h = interface m ∧
    ∀ ⦃images caller req j f⦄, Remote.Child images caller req j f →
      World.Calls.precompile f.codeAt = false → images f.codeAt = rt →
      req.method = h → req.method.accepts req.args = true →
      Token.Decodes m (World.Pure.input f) ∧ Token.arguments m (World.Pure.input f) = req.args ∧
      ∀ keys s, DSL.Examples.Token.Reachable s → Token.Represents keys (project j f.owner) s →
        Token.Covers keys (World.Pure.input f) (context j f) m →
        ∃ o, World.Execution.run j f = some o ∧ Token.External.Summary keys s j f o ∧
          (h.view = false → o.exit.success = true → Token.External.Success keys s j f m o)

theorem effects (check : supports hs = true) : Effects hs Token.code := by
  intro h mem
  obtain ⟨m,used,rfl⟩ := List.mem_map.mp (of_decide_eq_true (List.all_eq_true.mp check h mem))
  refine ⟨m,used,rfl,?_⟩
  intro images caller req j f child native installed abi valid
  obtain ⟨decoded,args⟩ := decode used abi child valid
  refine ⟨decoded,args,?_⟩
  intro keys s reachable rep cover
  have ready : Token.External.Ready keys s j f :=
    ⟨native,by rw [child.imagesEq,installed],reachable,rep,
      fun n actual => Token.unambiguous decoded actual ▸ cover⟩
  obtain ⟨o,ran,result⟩ := ready.exec
  exact ⟨o,ran,result,fun write => result.success decoded ((conform m used).2.2.1 write)⟩

open EVM.Deployment Token.Creation in
def Installed (init rt : Bytes) : Prop :=
  ∀ sender addr gas access keys, sender ≠ 0 → sender < 2^160 → deployGas sender addr access ≤ gas →
    let post := installed sender addr (initial addr access)
    EVM.Deployment.run init sender addr 0 gas access =
        .created rt post (deployGas sender addr access) ∧
      DSL.Examples.Token.Reachable (DSL.Examples.Token.deployed sender) ∧
      (Token.Represents keys post (DSL.Examples.Token.deployed sender) ↔
        Token.Apart keys (.balance sender))

theorem installed : Installed Token.init Token.code := by
  intro sender addr gas access keys good caller funded
  have result := Token.Creation.ready sender addr gas access keys good caller funded
  exact ⟨result.1,result.2.2.1,result.2.2.2.2⟩

end FormalEVM.IR.Auto.Batch.TokenPeer
