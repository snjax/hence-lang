import FormalEVM.LP.Fragment
import FormalEVM.CurveLP.Segments

namespace FormalEVM.CurveLP
open FormalEVM
set_option maxRecDepth 48000
set_option maxHeartbeats 4000000

def fragment : LP.Shared code where
  reject := 48
  reply := 52
  supply := 244
  total := 246
  owner := 277
  balance := 280
  pair := 315
  limitPC := 333
  spender := 365
  approveWrite := 397
  fromPair := 472
  receiver := 508
  movePC := 512
  funds := 518
  debit := 525
  debitWrite := 529
  current := 535
  creditWrite := 539
  sent := 545
  log := 583
  spend := 596
  ceiling := 623
  deduct := 637
  spendWrite := 641
  approvalData := 401
  transferData := 551
  rejectValid := by decide +kernel
  emitValid := by decide +kernel
  replyDest := by decide +kernel
  replyValid := by decide +kernel
  approvalTopic := by decide +kernel
  transferTopic := by decide +kernel
  totalOp := by decide +kernel
  balanceOp := by decide +kernel
  limitOp := by decide +kernel
  fundsOp := by decide +kernel
  currentOp := by decide +kernel
  ceilingOp := by decide +kernel
  approveWriteOp := by decide +kernel
  debitWriteOp := by decide +kernel
  creditWriteOp := by decide +kernel
  spendWriteOp := by decide +kernel
  getTotal := Paths.getTotal
  sendTotal := Paths.sendTotal
  getBalance := Paths.getBalance
  sendBalance := Paths.sendBalance
  getLimit := Paths.getLimit
  sendLimit := Paths.sendLimit
  approved := Paths.approved
  fromArgs := Paths.fromArgs
  sendArgs := Paths.sendArgs
  getFunds := Paths.getFunds
  enough := Paths.enough
  subtract := Paths.subtract
  getCurrent := Paths.getCurrent
  increase := Paths.increase
  delegated := Paths.delegated
  paid := Paths.paid
  paidFrom := Paths.paidFrom

end FormalEVM.CurveLP
