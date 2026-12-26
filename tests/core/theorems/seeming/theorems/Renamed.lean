import Hence.Theory
open Hence.Core Spec
hence_import Renamed from "../Renamed.hence"
theorem renamed (h : Life Renamed.spec) (G : Group) : h.gain G h.now.coin ≤ h.gain G h.now.coin := Int.le_refl _
