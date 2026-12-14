import FormalEVM.V1.Kept
import FormalEVM.V1.Commit

namespace FormalEVM.V1.Order.Kept
open World World.Execution DSL.Examples.V1
set_option maxRecDepth 12000

variable {p q : Process} {o : Order} {d : Direction} {buy : Bool} {x y dx dy : Nat}

theorem installed (h : o.Kept p q) (codeAt : image p = V1.code) : image q = V1.code := by
  rw [image,h.code,h.env]; exact codeAt

theorem mutable (h : o.Kept p q) (rw : p.env.readOnly = false) : q.env.readOnly = false := by
  rw [h.env]; exact rw

theorem seedStart (h : Order.seed.Kept p q) :
    q.cpu = Commit.seedStart (Pure.input q.env) (context q.journal q.env) := by
  rw [h.cpu,h.env]
  simp only [Order.second,Site.doneFrame,Packet.tail,List.append_assoc,Commit.seedStart]
  rfl

theorem tradeStart
    (h : (Order.trade dx dy x y d.inAsset buy.toNat).Kept p q) :
    q.cpu = Commit.tradeStart (context q.journal q.env) d buy x y dx dy := by
  rw [h.cpu,h.env]
  simp only [Order.second,Site.doneFrame,Packet.tail,List.append_assoc,Commit.tradeStart]
  rfl

end FormalEVM.V1.Order.Kept
