import Hence.Theory
open Hence.Core Spec
hence_import Box from "../Box.hence"
theorem hidden (h : Life Box.spec) : @LE.le Nat ⟨fun _ _ => True⟩ h.now.owed h.now.held := trivial
