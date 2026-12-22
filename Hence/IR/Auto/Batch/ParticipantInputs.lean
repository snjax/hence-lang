import Hence.IR.Auto.Batch.JournalParticipants
import Hence.IR.Auto.Batch.JournalBook

/-! Bound a ledger and its token books using top-level requests alone. This
    module does not run the deployment, replay a receipt or look up a slot.
    The same address restriction applies to transfers and approvals that
    ultimately fail or are discarded. -/
namespace Hence.IR.Auto.Batch.JournalReplay.Participants
open World World.Execution ServiceReplay ProjectReplay AddressBook FrameProof
attribute [local irreducible] Token.arg Token.sig Token.failed Token.dirty Leaf.matchesHeader
set_option maxHeartbeats 450000

private def pairAddrs (f : Frame) :=
  (Leaf.Ledger.key f).toList.flatMap fun p => [p.1,p.2]

private def refs (lp : Address) (books : List Book) (f : Frame) :=
  (if f.owner = lp then pairAddrs f else []) ++
    if books.any fun b => b.token == f.owner then participants f else []

def audience (lp : Address) (books : List Book) (f : Frame) :=
  f.sender.val :: f.owner.val :: refs lp books f

/-- Check addresses, including callees and senders. Amounts, gas and
    trailing data are never interpreted as extra addresses. -/
def preflight (who : List Nat) (lp : Address) (books : List Book) (xs : List Request) :=
  xs.all fun i => (audience lp books i.frame).all who.contains

/-- A convenience for selecting a domain before execution. The domain may
    instead be supplied independently of any sample. -/
def derive (lp : Address) (books : List Book) (xs : List Request) :=
  (books.map (·.creator.val) ++ xs.flatMap (fun i => audience lp books i.frame)).eraseDups

theorem derived (lp : Address) (books : List Book) (xs : List Request) :
    preflight (derive lp books xs) lp books xs = true := by
  simp only [preflight,List.all_eq_true,List.contains_iff_mem,derive,List.mem_eraseDups]
  exact fun i hi _ h => List.mem_append_right _ (List.mem_flatMap.mpr ⟨i,hi,h⟩)

/-- Upper bound on the address words consumed by both physical decoders
    after dispatch. A collision in the dispatch table can only make this
    check more conservative, even for a different ABI or malformed call. -/
private def width : Token.Method → Nat
  | .balanceOf | .approve | .transfer => 1
  | .transferFrom | .allowance => 2
  | _ => 0

private def checkedABI (h : DSL.Fixed.Header) :=
  (Token.bucket (Token.slot (EVM.methodID h.canonical))).all fun m =>
    h.layout.take (width m) == List.replicate (width m) .address

/-- A static test on the ABI of each route and the single dynamic query. -/
def abiOK (roles : List (List DSL.Fixed.Header)) (sig : DSL.Signature) :=
  roles.flatten.all checkedABI && (Token.bucket (Token.slot (EVM.methodID sig.canonical))).isNone

variable {who : List Nat} {lp : Address} {books : List Book} {parent child : Frame}
  {roles : List (List DSL.Fixed.Header)} {codes : List Bytes} {images : Remote.Images}
  {sig : DSL.Signature}

private theorem routed {targets} {r : DSL.Fixed.Request}
    (ok : DSL.Fixed.Routed roles targets r) : r.method ∈ roles.flatten := by
  induction roles generalizing targets with
  | nil => contradiction
  | cons hs rs ih =>
    cases targets with
    | nil => contradiction
    | cons a ns =>
      rw [List.flatten_cons,List.mem_append]
      exact Or.imp And.right (fun p => ih p) ok

private theorem word {ts : List DSL.Fixed.Atom} {args : List Nat} {n : Nat}
    (limited : DSL.Fixed.scopeArgs parent.sender.val parent.owner.val ts args)
    (address : ts[n]? = some .address) :
    let x := EVM.read 32 ((FrameProof.payload args).drop (32*n))
    x = parent.sender.val ∨ x = parent.owner.val := by
  induction ts generalizing args n with
  | nil => simp at address
  | cons t ts ih =>
    cases args with
    | nil => cases t <;> contradiction
    | cons x xs =>
      have bytes : FrameProof.payload (x::xs) = EVM.write 32 x ++ FrameProof.payload xs := rfl
      cases n with
      | zero =>
        cases Option.some.inj address
        have eq := limited.1
        have bound : x < 256^32 := by
          rcases eq with rfl|rfl <;> exact Nat.lt_trans (Fin.isLt _) (by decide +kernel)
        simpa only [bytes,Nat.mul_zero,List.drop_zero,Proof.Inline.read_prefix,EVM.read_write,
          Nat.mod_eq_of_lt bound] using eq
      | succ n =>
        rw [bytes,Nat.mul_succ,Nat.add_comm,← List.drop_drop]
        have drop := List.drop_left (l₁ := EVM.write 32 x) (l₂ := FrameProof.payload xs)
        rw [EVM.write_length] at drop
        rw [drop]
        apply ih _ address
        cases t <;> simp only [DSL.Fixed.scopeArgs] at limited <;> first | exact limited | exact limited.2

private theorem addresses {m : Token.Method} (sender : child.sender.val ∈ who)
    (selected : LP.dispatch (Pure.input child) = some m)
    (words : ∀ n, n < width m → Token.arg (Pure.input child) (4+32*n) ∈ who) :
    refs lp books child ⊆ who := by
  have both : Token.bucket (Token.slot (Token.sig (TokenPeers.boundary child).message.input)) = some m :=
    selected
  unfold refs
  apply List.append_subset.mpr
  constructor
  · split
    · simp only [pairAddrs,Leaf.Ledger.key,selected,Option.bind_some]
      split
      · cases m <;> simp [Leaf.Ledger.pair,LP.pairOf,sender]
        all_goals repeat' first | exact words 0 (by decide) | exact words 1 (by decide) | constructor
      · simp
    · simp
  · split
    · simp only [participants,Token.Message.touched,both,Option.map_some,Option.getD_some,
        Token.Message.keys]
      split
      · cases m <;> simp [Token.footprint,TokenPeers.boundary,sender]
        all_goals repeat' first | exact words 0 (by decide) | exact words 1 (by decide) | constructor
      · simp
    · simp

private theorem missed (noneSelected : LP.dispatch (Pure.input child) = none) :
    refs lp books child ⊆ who := by
  have both : Token.bucket (Token.slot (Token.sig (TokenPeers.boundary child).message.input)) = none :=
    noneSelected
  simp [refs,pairAddrs,Leaf.Ledger.key,noneSelected,participants,Token.Message.touched,both]

private theorem childRefs (ok : abiOK roles sig = true) (inside : audience lp books parent ⊆ who)
    (frame : Timed.ParticipantFrame roles codes images parent child) :
    refs lp books child ⊆ who := by
  obtain ⟨sender,_,_,_,req,_,route,_,_,abi,limited⟩ := frame
  have allowed := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).1 _ (routed route)
  have tag : Token.sig (Pure.input child) = EVM.methodID req.method.canonical := by
    simp only [Token.sig,Pure.input,abi,Remote.calldata,Proof.Inline.read_prefix,EVM.read_write]
    exact Nat.mod_eq_of_lt (EVM.methodID_lt _)
  cases bucket : LP.dispatch (Pure.input child) with
  | none => exact missed bucket
  | some m =>
    apply addresses (m := m) (by rw [sender]; exact inside (.tail _ (.head _))) bucket
    unfold LP.dispatch at bucket
    rw [tag] at bucket
    simp only [checkedABI,bucket,Option.all_some,beq_iff_eq] at allowed
    intro n lt
    have position : req.method.layout[n]? = some .address := by
      rw [← List.getElem?_take_of_lt lt,allowed,List.getElem?_replicate,ite_eq_left lt]
    have drop : child.data.drop 4 = FrameProof.payload req.args := by
      rw [abi,Remote.calldata]
      simpa only [EVM.write_length] using List.drop_left
        (l₁ := EVM.write 4 (EVM.methodID req.method.canonical)) (l₂ := FrameProof.payload req.args)
    simp only [Token.arg,Pure.input,← List.drop_drop,drop]
    exact inside ((word limited position).elim (fun h => h.symm ▸ .head _)
      (fun h => h.symm ▸ .tail _ (.head _)))

private theorem getterRefs (ok : abiOK roles sig = true) (payload : child.data = Dynamic.payload sig) :
    refs lp books child ⊆ who := by
  apply missed
  have tag : Token.sig (Pure.input child) = EVM.methodID sig.canonical := by
    simp only [Token.sig,Pure.input,payload,Dynamic.payload,EVM.read_write]
    exact Nat.mod_eq_of_lt (EVM.methodID_lt _)
  rw [LP.dispatch,tag]
  exact Option.isNone_iff_eq_none.mp (Bool.and_eq_true_iff.mp ok).2

private theorem tokenScope (f : Frame) (b : Book) (mem : b ∈ books)
    (own : f.owner = b.token) (safe : refs lp books f ⊆ who) :
    (TokenPeers.boundary f).message.touched ⊆ cells who := by
  have ok : books.any (fun t => t.token == f.owner) = true :=
    List.any_eq_true.mpr ⟨b,mem,beq_iff_eq.mpr own.symm⟩
  have localAddresses : participants f ⊆ who := by
    simp only [refs,ok,ite_true,List.append_subset] at safe
    exact safe.2
  intro c seen
  cases c with
  | balance x =>
    have inside : x ∈ who := localAddresses (List.mem_flatMap.mpr ⟨_,seen,.head _⟩)
    exact List.mem_append_left _ (List.mem_map_of_mem inside)
  | allowance x y =>
    have owner : x ∈ who := localAddresses (List.mem_flatMap.mpr ⟨_,seen,.head _⟩)
    have spender : y ∈ who := localAddresses (List.mem_flatMap.mpr ⟨_,seen,.tail _ (.head _)⟩)
    have pair : (x,y) ∈ pairs who := List.mem_flatMap.mpr ⟨x,owner,List.mem_map_of_mem spender⟩
    exact List.mem_append_right _ (List.mem_map_of_mem pair)

private theorem ofVisits {qs : List RecordedCall}
    (safe : ∀ f ∈ visits qs, refs lp books f ⊆ who) :
    inBook who lp books qs = true := by
  refine Bool.and_eq_true_iff.mpr ⟨List.all_eq_true.mpr ?_,List.all_eq_true.mpr ?_⟩
  · intro pair used
    obtain ⟨f,mem,hit⟩ := List.mem_filterMap.mp (List.mem_eraseDups.mp used)
    obtain ⟨seen,own⟩ := List.mem_filter.mp mem
    have actual := safe f seen
    simp only [refs,eq_of_beq own,ite_true,pairAddrs,hit,Option.toList_some,List.flatMap_cons,
      List.flatMap_nil,List.append_nil,List.append_subset,List.cons_subset] at actual
    exact List.contains_iff_mem.mpr (List.mem_flatMap.mpr ⟨_,actual.1.1,List.mem_map_of_mem actual.1.2.1⟩)
  · intro b mem
    apply AddressBook.covers.iff.mpr
    intro call entered
    obtain ⟨q,seen,called⟩ := List.mem_flatMap.mp entered
    rcases List.mem_append.mp called with root|nested
    · split at root
      next own =>
        cases List.mem_singleton.mp root
        exact fun _ use => tokenScope q.frame b mem (eq_of_beq own)
          (safe _ (List.mem_flatMap.mpr ⟨q,seen,.head _⟩)) use
      · contradiction
    · obtain ⟨x,found,rfl⟩ := List.mem_map.mp nested
      obtain ⟨child,own⟩ := List.mem_filter.mp found
      exact fun _ use => tokenScope x.frame b mem (of_decide_eq_true own) (safe _
        (List.mem_flatMap.mpr ⟨q,seen,.tail _ (List.mem_map.mpr ⟨x,child,rfl⟩)⟩)) use

/-- Transfer coverage for a parent's addresses to every observed child,
    including discarded children and reverted parents. -/
theorem ofParents {qs : List RecordedCall} (ok : abiOK roles sig = true)
    (directInputs : ∀ q ∈ qs, audience lp books q.frame ⊆ who)
    (foreign : ∀ q ∈ qs, q.frame.owner ≠ lp → ∀ x ∈ q.receipt.observed,
      Timed.ParticipantFrame roles codes images q.frame x.frame)
    (provider : ∀ q ∈ qs, q.frame.owner = lp → ∀ x ∈ q.receipt.observed,
      x.frame.data = Dynamic.payload sig) :
    inBook who lp books qs = true := by
  apply ofVisits
  intro f mem
  obtain ⟨q,seen,visit⟩ := List.mem_flatMap.mp mem
  rcases List.mem_cons.mp visit with rfl|nested
  · exact fun _ h => directInputs q seen (.tail _ (.tail _ h))
  obtain ⟨x,reach,rfl⟩ := List.mem_map.mp nested
  by_cases own : q.frame.owner = lp
  · exact getterRefs ok (provider q seen own x reach)
  · exact childRefs ok (directInputs q seen) (foreign q seen own x reach)

end Hence.IR.Auto.Batch.JournalReplay.Participants
