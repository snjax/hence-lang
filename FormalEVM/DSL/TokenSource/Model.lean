import FormalEVM.DSL.Examples.Interfaces

/- The certified target for this backend. Extended source is parsed independently
   and must denote this contract. No source-level Lean quotation is involved. -/
namespace FormalEVM.DSL.TokenSource

structure Parameters where
  contract : String
  label : String
  ticker : String
  places : Nat
  supply : Nat
  deriving Repr, DecidableEq

private abbrev plain (clause : Clause) : Rule := ⟨[], clause⟩

private abbrev nonzero (x : Expr) (error : String) : Rule :=
  plain (.require (.ne x (.addr 0)) (some ⟨"ERC20Invalid" ++ error,[.address],[x]⟩))

private abbrev sufficient (n available account : Expr) (error : String) : Rule :=
  plain (.require (.le n available) (some
    ⟨"ERC20Insufficient" ++ error,[.address,.uint,.uint],[account,available,n]⟩))

private abbrev emit (event : String) (x y n : Expr) : Rule :=
  plain (.emit ⟨event,[.address,.address,.uint],[x,y,n]⟩)

private abbrev move (src dst n : Expr) : List Rule :=
  let available := Expr.field "balance" src
  [plain (.check src), plain (.check dst), plain (.check n), nonzero dst "Receiver",
    plain (.check available), sufficient n available src "Balance",
    plain (.write available .unknown), plain (.write (.field "balance" dst) (.credit n)),
    emit "Transfer" src dst n]

abbrev model (p : Parameters) : Contract :=
  let a := Expr.arg 0
  let b := Expr.arg 1
  let n := Expr.arg 2
  let allowance := Expr.relation "limit" a .sender
  let supply := Expr.lit p.supply
  { name := p.contract
    fields := ["balance"]
    relations := ["limit"]
    invariants := [.sum "balance" supply]
    creation := [plain (.check .sender), nonzero .sender "Receiver",
      plain (.write (.field "balance" .sender) (.assign supply)),
      emit "Transfer" (.addr 0) .sender supply]
    methods :=
      [⟨⟨"name",[],.string,.view⟩,[],.text p.label⟩,
       ⟨⟨"symbol",[],.string,.view⟩,[],.text p.ticker⟩,
       ⟨⟨"decimals",[],.uint8,.view⟩,[],.byte p.places⟩,
       ⟨⟨"totalSupply",[],.uint,.view⟩,[],supply⟩,
       ⟨⟨"balanceOf",[.address],.uint,.view⟩,[],.field "balance" a⟩,
       ⟨⟨"allowance",[.address,.address],.uint,.view⟩,[],.relation "limit" a b⟩,
       ⟨⟨"transfer",[.address,.uint],.bool,.nonpayable⟩,
         plain (.check .sender) :: nonzero .sender "Sender" :: move .sender a b,.boolean true⟩,
       ⟨⟨"approve",[.address,.uint],.bool,.nonpayable⟩,
         [plain (.check .sender), nonzero .sender "Approver", nonzero a "Spender",
          plain (.write (.relation "limit" .sender a) (.assign b)),
          emit "Approval" .sender a b],.boolean true⟩,
       ⟨⟨"transferFrom",[.address,.address,.uint],.bool,.nonpayable⟩,
         plain (.check .sender) :: plain (.check allowance) :: sufficient n allowance .sender "Allowance" ::
         nonzero a "Approver" :: nonzero .sender "Spender" ::
         ⟨[.ne n (.lit 0),.ne allowance (.lit (2^256-1))],.write allowance (.debit n)⟩ ::
         move a b n,.boolean true⟩]
    events := Examples.TokenABI.events
    errors := Examples.TokenABI.errors }

end FormalEVM.DSL.TokenSource
