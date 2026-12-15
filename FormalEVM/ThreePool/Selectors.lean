-- Generated from the Fixed ABI, in declaration order.
import FormalEVM.DSL.ThreePool.Contract
import FormalEVM.IR.FixedEntry

namespace FormalEVM.ThreePool
open IR DSL.ThreePool
set_option maxRecDepth 64000
set_option maxHeartbeats 80000000

def tags : List Nat := [4098277840, 3145436032, 948166937, 1159057139, 1577927743, 119611127, 1039147300, 3971319461, 2681924108, 3425380311, 441254354, 1008041572, 1427793288, 1532630119, 1326644887, 577257723, 1799625280, 1780221358, 2264658323, 3806843492, 818233477, 1380727041, 3815344211, 809957746, 3328247383, 1224978641, 3721019203, 4276353017, 2376452955, 1409894682, 3031791533, 545326700, 335880840, 1079912696, 3768628614, 1483214091, 3816965218, 515952065]

theorem selectors : abi.methods.map FixedEntry.tag = tags := by decide +kernel

theorem allTags : methods.map (fun d => FixedEntry.tag d.header) = tags := by
  rw [← selectors]
  exact (List.map_map ..).symm

end FormalEVM.ThreePool
