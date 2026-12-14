import FormalEVM.LP.Fragment
import FormalEVM.LP.Segments

namespace FormalEVM.LP
open FormalEVM
set_option maxRecDepth 48000
set_option maxHeartbeats 4000000

def fragment : LP.Fragment code where
  reject := 48
  reply := 52
  supply := 146
  total := 148
  owner := 179
  balance := 182
  pair := 217
  limitPC := 235
  spender := 267
  approveWrite := 289
  fromPair := 364
  receiver := 400
  movePC := 404
  funds := 410
  debit := 417
  debitWrite := 421
  current := 427
  creditWrite := 431
  sent := 437
  log := 475
  spend := 488
  ceiling := 507
  deduct := 514
  spendWrite := 518
  approvalData := 293
  transferData := 443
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
  setLimit := Paths.setLimit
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
  getCeiling := Paths.getCeiling
  permitted := Paths.permitted
  decrease := Paths.decrease
  deducted := Paths.deducted

end FormalEVM.LP
