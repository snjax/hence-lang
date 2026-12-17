import FormalEVM.IR.Auto.Batch.FixedActivation
import FormalEVM.IR.Auto.TokenOrigins

/-! Check the precise persistent image of each token at client activation.
    One slot carries the initial issue. Shield checks that all other slots
    stayed empty. Future journals select their own keys, without a trace
    whitelist or a global assumption about hashing. -/
namespace FormalEVM.IR.Auto.Batch.ProjectReplay
open World World.Execution ServiceReplay
attribute [local irreducible] Token.balanceSlot Token.code

def Book.protectedSlots (b : Book) : Shield.Domain :=
  fun k => decide (k ≠ Token.balanceSlot b.creator.val)

def Book.seed (b : Book) (d : Start) (images : Images) (txs : List Transaction) :=
  decide (b.token ≠ d.request.addr ∧ b.creator.val ≠ 0 ∧ Calls.precompile b.token = false ∧
    d.peers.code b.token = Token.code ∧
    d.peers.state.current b.token (Token.balanceSlot b.creator.val) = DSL.Examples.Token.supply) &&
  Shield.cleanStart b.protectedSlots b.token images txs

def seeds (images : Images) (txs : List Transaction) (books : List Book) :=
  (locate images txs).any fun d => books.all fun b => b.seed d images txs

variable {images : Images} {txs : List Transaction} {d : Start} {b : Book}

theorem Book.origin {rt : Bytes} {s : EVM.Storage.State} {op : Opening}
    (ok : b.seed d images txs = true) (found : locate images txs = some d) :
    TokenPeers.Origin b.token b.creator (Creation.activate d.request.addr rt s d.peers op) := by
  obtain ⟨valid,clean⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨ne,creator,native,code,mint⟩ := of_decide_eq_true valid
  have clear := Shield.clearStart clean found (by intro k _; rfl)
  obtain ⟨img,slots,_⟩ := Creation.others (code := rt) (s := s)
    (peers := d.peers) (opening := op) ne
  refine ⟨creator,native,img.trans code,slots.trans ?_⟩
  funext k
  change d.peers.state.current b.token k =
    if k = Token.balanceSlot b.creator.val then DSL.Examples.Token.supply else 0
  split
  · subst k; exact mint
  · exact clear k (decide_eq_true ‹_›)

/-- The same journal and final ledger as the network certificate, even if a
    parent rolled back. Each book has its own separation obligation. -/
def BooksFromActivation (init rt : Bytes) (peers : Images) (txs : List Transaction)
    (books : List Book) : Prop :=
  ∀ d, locate ((init,rt)::peers) txs = some d →
    ∀ s (op : Opening),
      let j := Creation.activate d.request.addr rt s d.peers op
      (∀ b ∈ books, TokenPeers.Origin b.token b.creator j) ∧
      ∀ xs qs k, driveJournal j xs = some (qs,k) →
        (∀ q ∈ qs, q.frame.codeAt = q.frame.owner) →
        ∀ b ∈ books, Token.separated (TokenPeers.cells b.token b.creator [] qs) = true →
          TokenPeers.Accounted b.token b.creator j qs k

theorem booksFromActivation {init rt : Bytes} {peers : Images} {books : List Book}
    (ok : seeds ((init,rt)::peers) txs books = true) :
    BooksFromActivation init rt peers txs books := by
  intro d found s op j
  simp only [seeds,found,Option.any_some] at ok
  have origins : ∀ b ∈ books, TokenPeers.Origin b.token b.creator j :=
    fun b m => Book.origin (List.all_eq_true.mp ok b m) found
  exact ⟨origins,fun _ _ _ ran direct b m => TokenPeers.fromOrigin (origins b m) ran direct⟩

end FormalEVM.IR.Auto.Batch.ProjectReplay
