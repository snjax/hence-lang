import FormalEVM.Proof.Cell.Certified
import FormalEVM.DSL.Cell.Mean

namespace FormalEVM.Proof.Cell
open EVM DSL.Cell.Mean
open World.Surface (Single Decodes args)
set_option maxRecDepth 10000

/-- Each frame has its own budget, raw calldata and environment. -/
structure Invocation where
  input : Input
  env : Storage.Env
  gas : Nat
  /-- Absent for a nested frame. Supply the transaction's access list,
      possibly empty, to start a new transaction at this account. -/
  fresh : Option Deployment.AccessList := none

def Invocation.enter (i : Invocation) (s : Storage.State) : Storage.State :=
  let journal := match i.fresh with
    | none => s
    | some access => Deployment.initial i.env.self access
  { journal with current := s.current }

def Invocation.context (i : Invocation) (s : Storage.State) : Storage.Env :=
  { i.env with original := if i.fresh.isSome then s.current else i.env.original }

def Invocation.run (i : Invocation) (rt : Bytes) (s : Storage.State) : Storage.Outcome :=
  Storage.run rt i.input (i.context s) i.gas (i.enter s)

/-- Frame budgets exclude transaction fees. A new transaction resets warmth,
    refunds and the original storage snapshot. Within one transaction the
    caller supplies the original snapshot, and the journal carries over. -/
def series (rt : Bytes) (s : Storage.State) : List Invocation → List Result × Storage.State
  | [] => ([],s)
  | i :: is =>
    let (r,t) := i.run rt s
    let (rs,final) := series rt t is
    (r :: rs,final)

def values (u : String) (i : Invocation) : Result → List Nat
  | .done false _ _ => if read 4 i.input.data = methodID (u ++ "(uint256)")
    then [read 32 (i.input.data.drop 4)] else []
  | _ => []

def inputs (u : String) : List Invocation → List Result → List Nat
  | i :: is, r :: rs => values u i r ++ inputs u is rs
  | _, _ => []

def denied (u : String) (i : Invocation) :=
  i.env.static = true ∧ read 4 i.input.data = methodID (u ++ "(uint256)")

/-- For d ≥ 2, all typed mutable inputs are arithmetically valid.
    A failed frame requires malformed calldata, nonzero call value, a static
    update or an insufficient budget. -/
def Explained (c : DSL.Contract) (bound : Nat) (u : String) (i : Invocation) (x : Nat) : Result → Prop
  | .unsupported => False
  | .exception => i.gas < bound ∨ denied u i ∨ ¬ Single c i.input
  | .done true data _ => data = [] ∧ (denied u i ∨ ¬ Single c i.input)
  | .done false data _ => data = write 32 x ∧ ¬ denied u i ∧ Single c i.input

/-- Every successful getter and setter must return the exact floor of
    the unrounded reference for its own committed prefix, in ABI bytes. -/
def Audit (c : DSL.Contract) (bound d x : Nat) (u : String) (prior : List Nat) :
    List Invocation → List Result → Prop
  | [], [] => True
  | i :: is, r :: rs =>
    let ys := prior ++ values u i r
    let q := reference d x ys
    Explained c bound u i (q.num/q.den) r ∧ Audit c bound d x u ys is rs
  | _, _ => False

variable {c : DSL.Contract} {slot viewName updateName : String} {guarded : Bool}
  {d bound : Nat} {rt : Bytes} {i : Invocation} {m : DSL.Signature} {s next : Storage.State}
  {start z t : DSL.State} {ys : List Nat} {o : DSL.Outcome} {r : Result}

private theorem specified (shape : DSL.Cell.Shape c slot viewName updateName (formula d) guarded)
    (divisor : 2 ≤ d) (addr : i.env.caller < 2^160) (dec : Decodes c m i.input)
    (rep : Represents slot s z)
    (admit : c.admits m.name
      {args := args m i.input,sender := i.env.caller,read := z,static := i.env.static}
      [] o t) :
    (o.result = .success (t (.scalar slot)) ∧ ¬ (i.env.static = true ∧ m.name = updateName)) ∨
    (o.result = .failure .staticViolation ∧ (i.env.static = true ∧ m.name = updateName)) := by
  obtain ⟨input,env,gas,fresh⟩ := i
  obtain ⟨mem,valid⟩ := dec
  rw [DSL.Contract.abi,shape.methods] at mem
  simp only [List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at mem
  have user : DSL.Ty.address.fits env.caller = true := decide_eq_true addr
  have fit : z (.scalar slot) < 2^256 := rep.1 ▸ rep.2
  rcases mem with rfl|rfl
  · obtain ⟨rfl,rfl⟩ := (DSL.Cell.read shape user (decide_eq_true fit)).mp admit
    exact .inl ⟨rfl,fun h => shape.2.1 h.2⟩
  · have right : read 32 (input.data.drop 4) < 2^256 := read_lt 32 _
    obtain ⟨rfl,rfl⟩ := (DSL.Cell.update shape user (decide_eq_true right)).mp admit
    simp only [DSL.Cell.after,DSL.Cell.success (computes divisor fit right)]
    cases env.static <;> simp [DSL.Cell.setter,DSL.Cell.put]

private theorem decoded (shape : DSL.Cell.Shape c slot viewName updateName (formula d) guarded)
    (diff : methodID (viewName ++ "()") ≠ methodID (updateName ++ "(uint256)"))
    (dec : Decodes c m i.input) :
    (denied updateName i ↔ i.env.static = true ∧ m.name = updateName) ∧
      ∀ bytes gas, values updateName i (.done false bytes gas) =
        (if m.name = updateName then args m i.input else []) := by
  obtain ⟨mem,_,_,sel,_⟩ := dec
  rw [DSL.Contract.abi,shape.methods] at mem
  simp only [List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · simp only [DSL.Cell.getter,DSL.Signature.canonical,String.append_assoc] at sel
    change read 4 i.input.data = methodID (viewName ++ "()") at sel
    simp [denied,values,sel,diff,DSL.Cell.getter,shape.2.1]
  · simp only [DSL.Cell.setter,DSL.Signature.canonical,String.append_assoc] at sel
    change read 4 i.input.data = methodID (updateName ++ "(uint256)") at sel
    simp [denied,values,sel,DSL.Cell.setter]
    rfl

private theorem follow (proof : Refines c slot rt bound) (closed : Rejects c rt)
    (shape : DSL.Cell.Shape c slot viewName updateName (formula d) guarded)
    (diff : methodID (viewName ++ "()") ≠ methodID (updateName ++ "(uint256)"))
    (divisor : 2 ≤ d) (addr : i.env.caller < 2^160) (rep : Represents slot s z)
    (prior : History c updateName start ys z) (eq : i.run rt s = (r,next)) :
    (∀ k, k ≠ 0 → next.current k = s.current k) ∧
      Explained c bound updateName i (next.current 0) r ∧
      ∃ t, Represents slot next t ∧ History c updateName start (ys ++ values updateName i r) t := by
  unfold Invocation.run at eq
  by_cases single : Single c i.input
  · obtain ⟨m,dec,_⟩ := id single
    obtain ⟨out,t,graph,_,frame,actual⟩ :=
      proof i.input (i.context s) _ (i.enter s) z m addr rep dec
    rw [eq] at frame actual
    have admit := (graph out t).mpr ⟨rfl,rfl⟩
    have result := specified shape divisor addr dec rep admit
    obtain ⟨static,read⟩ := decoded (i := i) shape diff dec
    rw [←static] at result
    refine ⟨frame,?_⟩
    cases r with
    | unsupported => exact False.elim actual
    | exception =>
      obtain ⟨rfl,low⟩ := actual
      refine ⟨?_,z,rep,by simpa [values] using prior⟩
      rcases low with gas|bad
      · exact .inl gas
      rcases result with ⟨ok,_⟩|⟨_,no⟩
      · cases ok.symm.trans bad
      · exact .inr (.inl no)
    | done reverted data gas =>
      cases reverted with
      | true =>
        obtain ⟨rfl,raw,fault⟩ := actual
        refine ⟨⟨raw,?_⟩,z,rep,by simpa [values] using prior⟩
        rcases result with ⟨ok,_⟩|⟨_,no⟩
        · rcases fault with f|f <;> cases ok.symm.trans f
        · exact .inl no
      | false =>
        obtain ⟨post,n,ok,ret⟩ := actual
        rcases result with ⟨val,mutable⟩|⟨bad,_⟩
        · refine ⟨⟨?_,mutable,single⟩,t,post,?_⟩
          · rw [post.1,ret,DSL.Result.success.inj (ok.symm.trans val)]
          · have extended := prior.call admit
            simp only [accepted,ok] at extended
            rw [read]
            exact extended
        · cases ok.symm.trans bad
  · obtain ⟨cost,bad⟩ := closed i.input (i.context s) i.gas (i.enter s) single
    rw [bad,refused] at eq
    split at eq
    · cases eq
      exact ⟨fun _ _ => rfl,.inr (.inr single),z,rep,by simpa [values] using prior⟩
    · cases eq
      exact ⟨fun _ _ => rfl,⟨rfl,.inr single⟩,z,rep,by simpa [values] using prior⟩

variable {calls : List Invocation} {rs : List Result} {final : Storage.State}

/-- Lift a DSL prefix through any further sequence of real interpreter exits.
    ABI failures, exceptions and static calls cannot contribute to the reference sequence.
    The caller and budget can change independently at every invocation. -/
theorem Refines.history (proof : Refines c slot rt bound) (closed : Rejects c rt)
    (shape : DSL.Cell.Shape c slot viewName updateName (formula d) guarded)
    (diff : methodID (viewName ++ "()") ≠ methodID (updateName ++ "(uint256)"))
    (divisor : 2 ≤ d) (addr : ∀ i ∈ calls, i.env.caller < 2^160) (rep : Represents slot s z)
    (prior : History c updateName start ys z)
    (run : series rt s calls = (rs,final)) :
    (∀ k, k ≠ 0 → final.current k = s.current k) ∧
      Audit c bound d (start (.scalar slot)) updateName ys calls rs ∧
      ∃ t, Represents slot final t ∧
        History c updateName start (ys ++ inputs updateName calls rs) t := by
  induction calls generalizing s z ys rs final with
  | nil =>
    cases run
    exact ⟨fun _ _ => rfl,trivial,z,rep,by simpa [inputs] using prior⟩
  | cons i more ih =>
    rcases eq : i.run rt s with ⟨r,t⟩
    rcases tail : series rt t more with ⟨os,endState⟩
    simp only [series,eq,tail] at run
    cases run
    obtain ⟨frame,explained,u,post,next⟩ :=
      follow proof closed shape diff divisor (addr i (by simp)) rep prior eq
    obtain ⟨rest,audit,last,fin,h⟩ :=
      ih (fun x hx => addr x (List.mem_cons_of_mem _ hx)) post next tail
    have equal := post.1.trans (next.tight shape (by omega)).exact
    rw [equal] at explained
    exact ⟨fun k hk => (rest k hk).trans (frame k hk),⟨explained,audit⟩,last,fin,
      by simpa [inputs,List.append_assoc] using h⟩

variable {prices : Prices} {init : Bytes} {intrinsic paid fee : Nat}

/-- For a deployed cell, compare actual exits with the exact rational
    recurrence on committed inputs. The denominator is d^k for k such inputs. -/
structure Rounded (c : DSL.Contract) (bound d : Nat) (updateName : String)
    (s : Storage.State) (calls : List Invocation) (rs : List Result)
    (final : Storage.State) : Prop where
  framed : ∀ k, k ≠ 0 → final.current k = s.current k
  word : final.current 0 < modulus
  every : Audit c bound d (s.current 0) updateName [] calls rs
  exact : let q := reference d (s.current 0) (inputs updateName calls rs)
          final.current 0 = q.num / q.den
  error : let ys := inputs updateName calls rs
          ∃ r, (reference d (s.current 0) ys).num =
            final.current 0 * d ^ ys.length + r ∧ r < d ^ ys.length

theorem Package.history (cert : Package prices c init rt intrinsic paid fee)
    (shape : DSL.Cell.Shape c slot viewName updateName (formula d) guarded) (divisor : 2 ≤ d)
    (addr : ∀ i ∈ calls, i.env.caller < 2^160)
    (word : s.current 0 < modulus) (run : series rt s calls = (rs,final)) :
    Rounded c (22113+prices.updateCost+fee) d updateName s calls rs final := by
  obtain ⟨s',v',u',expr,g',other,diff,proof,actual,_⟩ := cert.model
  have slots : [s'] = [slot] := (congrArg DSL.Contract.scalars other.2.2.2).symm.trans
    (congrArg DSL.Contract.scalars shape.2.2.2)
  have names : [v',u'] = [viewName,updateName] :=
    congrArg (List.map (fun m : DSL.Method => m.name)) (other.methods.symm.trans shape.methods)
  simp only [List.cons.injEq,and_true] at slots names
  subst s'
  obtain ⟨rfl,rfl⟩ := names
  let z := DSL.Cell.put DSL.empty slot (s.current 0)
  have rep : Represents slot s z := ⟨by simp [z,DSL.Cell.put],word⟩
  obtain ⟨frame,audit,t,last,history⟩ :=
    proof.history (actual.rejects other diff) shape diff divisor addr rep .nil run
  rw [List.nil_append] at history
  refine ⟨frame,last.2,?_,?_,?_⟩
  · rw [rep.1]; exact audit
  · dsimp only; rw [rep.1,last.1]
    exact (history.tight shape (by omega)).exact
  · dsimp only; rw [rep.1,last.1]
    exact history.error shape (by omega)

/-- Start with the actual result of creation and execute the installed bytes.
    Creation establishes both the initial slot value and the deployed runtime. -/
theorem Package.lifetime {creator account value budget used : Nat}
    {access : EVM.Deployment.AccessList} {code : Bytes}
    (cert : Package prices c init rt intrinsic paid fee)
    (shape : DSL.Cell.Shape c slot viewName updateName (formula d) guarded) (divisor : 2 ≤ d)
    (sender : creator < 2^160)
    (created : EVM.Deployment.run init creator account value budget access = .created code s used)
    (addr : ∀ i ∈ calls, i.env.caller < 2^160)
    (run : series code s calls = (rs,final)) :
    value = 0 ∧ code = rt ∧ s = EVM.Deployment.initial account access ∧
      used = paid + EVM.Deployment.accessFee access ∧
      c.initializes creator [] {result := .success 0} DSL.empty ∧
      Rounded c (22113+prices.updateCost+fee) d updateName s calls rs final := by
  rw [cert.deployment.receipt] at created
  split at created
  next zero =>
    unfold EVM.Deployment.install at created
    split at created
    · cases created
    split at created
    · cases created
    cases created
    exact ⟨zero,rfl,rfl,rfl,
      (cert.deployment.initSpec creator (decide_eq_true sender) _ _).mpr ⟨rfl,rfl⟩,
      cert.history shape divisor addr (by change 0 < modulus; decide) run⟩
  · unfold EVM.Deployment.reject at created
    split at created
    · cases created
    split at created <;> cases created

end FormalEVM.Proof.Cell
