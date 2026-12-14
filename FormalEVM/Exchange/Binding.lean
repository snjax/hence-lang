import FormalEVM.LP.Fragment
import FormalEVM.Exchange.Segments

namespace FormalEVM.Exchange
open FormalEVM
set_option maxRecDepth 48000
set_option maxHeartbeats 4000000

def fragment : LP.Fragment code where
  reject := 48
  reply := 299
  supply := 312
  total := 314
  owner := 340
  balance := 343
  pair := 373
  limitPC := 391
  spender := 417
  approveWrite := 439
  fromPair := 507
  receiver := 536
  movePC := 540
  funds := 546
  debit := 553
  debitWrite := 557
  current := 563
  creditWrite := 567
  sent := 573
  log := 611
  spend := 624
  ceiling := 643
  deduct := 650
  spendWrite := 654
  approvalData := 443
  transferData := 579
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

end FormalEVM.Exchange
