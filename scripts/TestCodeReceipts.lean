import FormalEVM.World.CodeReceipts
import FormalEVM.Flash.History

namespace FormalEVM.TestCodeReceipts
open World World.Execution World.Execution.Coverage

-- No run hypothesis on the lender, borrower, token, or any subcall.
-- The client address is a deployment parameter. Supported binds the
-- borrower argument of an admissible loan to that installed client.
theorem flash [Flash.ClientSite] {scope : Token.Scope} {j : State} {f : Frame}
    {z : Flash.System} (linked : Flash.Linked scope j z) (admitted : Flash.Supported f) :
    Receipts j f (fun a => ∃ t, Flash.Step scope j z f a t ∧ Flash.Linked scope a.pending t) :=
  Receipts.of_transition (Flash.single linked admitted)

example [Flash.ClientSite] {scope : Token.Scope} {j k : State} {f g : Frame}
    {z : Flash.System} (linked : Flash.Linked scope j z) (admitted : Flash.Supported f)
    (path : Descendant j f k g) : ∃ b, run k g = some b :=
  (flash linked admitted).nested path

example [Flash.ClientSite] {scope : Token.Scope} {j : State} {f : Frame}
    {z : Flash.System} (linked : Flash.Linked scope j z) (admitted : Flash.Supported f) :
    Children j f :=
  (flash linked admitted).children

-- At an immediate callback, retain the same lender transition that
-- consumes this callback's receipt.
example [Flash.ClientSite] {scope : Token.Scope} {j : State} {f : Frame}
    {z : Flash.System} (linked : Flash.Linked scope j z) (admitted : Flash.Supported f)
    {p : Process} {ticket : Call} (path : Reached (start j f) p) (move : step p = .enter ticket) :
    ∃ b a, run ticket.entry ticket.child = some b ∧ eval j (resume ticket b) = some a ∧
      run j f = some a ∧ ∃ t, Flash.Step scope j z f a t ∧ Flash.Linked scope a.pending t :=
  (flash linked admitted).called path move

-- A partial specification is insufficient even if it holds on every
-- successful return. The independent certificate must prove existence.
example {j : State} {f : Frame} {post : Outcome → Prop}
    (_conditional : ∀ a, run j f = some a → post a) : True := by
  fail_if_success have _ : Receipts j f post := Receipts.of_spec _conditional
  trivial

end FormalEVM.TestCodeReceipts
