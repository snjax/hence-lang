import FormalEVM.ThreePool.All
open FormalEVM IR IR.Auto DSL.ThreePool ThreePool

set_option maxRecDepth 64000
set_option maxHeartbeats 5000000

-- Reordered independent certificates, with getters first.
certify_entries reordered, linked for Pool using
    (code, plan, storage, Events.all, methods, entries) from [
  publicReads, deposited.2, sequences.2, amplification.2, virtual.2, estimated.2,
  prices.2, swapped.2, removal.2, unbalanced.2, singleViewed.2, singleRemoved.2,
  schedule.2, freeze.2, proposalEvents.2, applyEvents.2, localWrites.2, remotes.2]

-- Omission, duplicate, equal-size substitution and an out-of-bounds row.
example : ¬ ((reordered.tail.flatMap Coverage.Group.indices).Perm (List.range methods.length)) :=
  by decide +kernel

example : ¬ (((groups_for [virtual.2] ++ reordered).flatMap Coverage.Group.indices).Perm
    (List.range methods.length)) := by decide +kernel

example : ¬ (((groups_for [publicReads,estimated.2] ++ reordered.drop 2).flatMap Coverage.Group.indices).Perm
    (List.range methods.length)) := by decide +kernel

example : ¬ (((groups_for [publicReads] ++ [Coverage.Group.mk (σ := Pool) [38] .write] ++ reordered.drop 2).flatMap Coverage.Group.indices).Perm
    (List.range methods.length)) := by decide +kernel

