"""Rebuild, pin byte lists and theorem statements, audit axioms and replay Lean modules."""
import argparse
import check_batch_imports
from concurrent.futures import ThreadPoolExecutor, as_completed
from contextlib import contextmanager
import hashlib
import lake_build
import os
import upgrade
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tomllib
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
WORK = ROOT / ".work"
LIB = ROOT / ".lake/build/lib/lean"
OPS = {"Add": ("771602f7", 43, 89, 81), "Sub": ("b67d77c5", 43, 95, 87),
       "Mul": ("c8a4ac9c", 43, 116, 108), "Div": ("a391c15b", 43, 88, 80)}
ROOTS = [f"Certificates.{op}.certified" for op in OPS] + [
    "DSL.Fixed.Property.Claim.histories", "DSL.Fixed.Property.Claim.step",
    "IR.Auto.Batch.Timed.Certified.property", "IR.Auto.Batch.Timed.Total.exact",
    "DSL.Property.Factory.Claim.histories", "DSL.Property.Factory.Claim.resolve",
    "IR.Auto.Runtime.histories", "IR.Auto.Runtime.worldHistories",
    "IR.Auto.instruction", "IR.Auto.rejectDestination",
    "DSL.Property.Claim.histories", "IR.Auto.Verified.histories", "IR.Checked.Prepared.certify",
    "IR.Auto.productFits", "IR.Auto.Compatible.migrate", "IR.Auto.Verified.fresh",
    "IR.Auto.Version.program", "IR.Auto.Compatible.migrateVersion",
    "IR.Auto.Retention.KeepsABI.checked", "IR.Auto.Retention.KeepsBehavior.checked",
    "IR.Auto.Retention.KeepsBehavior.runtime", "IR.Auto.RetainedVersion.replacement",
    "IR.Auto.Migrates.transactions", "IR.Auto.Migration.equal", "IR.Auto.Migration.unchanged",
    "IR.Auto.Migration.bank", "IR.Auto.Migration.vacant", "IR.Auto.Migration.valid",
    "IR.Auto.ExecutableMigration.transactions", "IR.Auto.Migration.Applied.touch",
    "IR.Auto.Migration.Applied.store", "IR.Auto.Migration.Applied.admissible", "IR.Auto.Migration.Executes.world",
    "Proof.Account.Proxy.Recode.runs", "Proof.Account.Proxy.Recode.allowed",
    "IR.Auto.Migration.independent", "IR.Auto.Migration.Applied.active", "IR.Auto.Migration.denied",
    "IR.Auto.Migration.Activates.world", "IR.Auto.Migration.initial", "IR.Auto.Migration.repeated",
    "IR.Auto.Migration.bounded", "IR.Auto.Migration.ordinary", "IR.Auto.ProxyMigration.protocol",
    "IR.Auto.BoundedMigration.protocol", "IR.Auto.BoundedDeployment.launch", "IR.Auto.BoundedSequence.launch",
    "IR.Auto.Migration.Boot.installs", "IR.Auto.Migration.Boot.launch", "IR.Auto.ProxyDeployment.launch",
    "IR.Auto.ProxySequence.launch", "IR.Auto.BoundedSequence.withReaders",
    "IR.Auto.Migration.Relay.route", "IR.Auto.Migration.Reader.Checked.execute",
    "IR.Auto.BoundedSequence.withFunding", "IR.Auto.Migration.Reader.Checked.funded",
    "IR.Auto.Rights.checked", "IR.Auto.ProxyFunded.withRights",
    "IR.Auto.Migration.Series.usable", "IR.Auto.Migration.Series.appendOne",
    "IR.Auto.Migration.Series.Linked.live", "IR.Auto.Migration.Series.tracked",
    "IR.Auto.Migration.Series.ordered", "IR.Auto.ProxyRights.histories",
    "IR.Auto.ProxyRights.system", "IR.Auto.Migration.Series.keepsCode",
    "IR.Auto.Migration.Series.StepFor.code", "IR.Auto.Migration.Series.Linked.observed",
    "Proof.StaticForward.Refines.restored", "IR.Auto.Migration.Reader.restore", "IR.Auto.Migration.Series.mixed",
    "IR.Auto.Migration.Relay.Installed.extend", "IR.Auto.Migration.canRead", "IR.Auto.ProxyClients.histories",
    "IR.Auto.Runtime.world", "IR.Auto.Runtime.receipt", "IR.Auto.WorldReady.reframe",
    "IR.Auto.Runtime.explains", "IR.Auto.Runtime.success", "IR.Auto.Verified.worldHistories",
    "IR.Auto.Grouped.runtime", "IR.Auto.Grouped.route",
    "IR.Auto.Compact.runtime", "IR.Auto.Linear.runtime", "IR.Auto.Table.runtime", "IR.Auto.Verified.installed",
    "IR.Auto.Parameterized.installed", "IR.Auto.Parameterized.progress", "IR.Auto.Parameter.run",
    "IR.Auto.Constructed.created", "IR.Auto.Constructed.installed", "IR.Auto.Constructed.progress",
    "IR.Auto.Constructed.denied",
    "IR.Auto.Verified.creationGas", "IR.Auto.Parameterized.creationGas",
    "IR.Auto.Constructed.creationGas", "IR.Auto.Routed.gas",
    "IR.Auto.Batch.Timed.run", "IR.Auto.Batch.Timed.Verified.deployed",
    "IR.Auto.Batch.Timed.Verified.progress", "IR.Auto.Batch.Timed.Verified.denied",
    "IR.Auto.Genesis.run", "IR.Auto.Genesis.fresh", "IR.Checked.Update.Certified.refines",
    "Proof.StaticForward.exactRun", "Proof.StaticForward.unsupported",
    "Proof.StaticForward.certify", "Proof.StaticForward.Standalone.assumed", "Proof.StaticForward.link",
    "Proof.StaticForward.Refines.isolated", "IR.Checked.Update.Applied.abi",
    "IR.Auto.Screen.clean", "IR.Auto.WP.Trace.sound", "IR.Auto.Surface.link", "ThreePool.publicReads",
    "IR.Auto.Indexed.runtime", "IR.Auto.GuardedArms.runtime", "IR.Auto.uniqueTags",
    "IR.Bucket.routePrefix", "IR.Bucket.prefixCost", "IR.Checked.Update.Gated.certify",
    "IR.Auto.FrameProof.Remote.Trace.sound", "IR.Auto.FrameProof.Remote.link",
    "IR.Auto.FrameProof.Remote.readScale", "IR.Auto.FrameProof.Remote.Sequence.scaleBlock",
    "IR.Auto.FrameProof.Remote.guardedSubtract", "IR.Auto.FrameProof.Remote.positiveDifference",
    "IR.Auto.FrameProof.Remote.scaledQuotientSucc", "IR.Auto.FrameProof.Remote.scaledQuotientWord",
    "IR.Auto.FrameProof.symbolic", "ThreePool.localWrites", "ThreePool.applyEvents",
    "ThreePool.proposalEvents", "ThreePool.amplification", "ThreePool.freeze",
    "ThreePool.schedule", "IR.Auto.FrameProof.Arithmetic.resume",
    "ThreePool.prices", "ThreePool.dyFormula", "ThreePool.underlyingFormula",
    "IR.Auto.FrameProof.Query.arbitrary", "IR.Auto.FrameProof.Remote.Sequence.Trace.sound",
    "IR.Auto.FrameProof.Remote.Sequence.certify", "ThreePool.sequencePaths",
    "ThreePool.tradeRejected", "IR.Auto.FrameProof.Remote.Sequence.boundedIndex",
    "IR.Auto.Batch.Timed.Exact.preserved", "IR.Auto.Batch.Timed.Certified.lifetime",
    "IR.Auto.Coverage.Complete.strictHistory", "IR.Auto.Coverage.StrictStep.rejection",
    "IR.Auto.Batch.Timed.Lifetime.isolation", "IR.Auto.Batch.PairNetwork.isolation",
    "IR.Auto.Batch.Timed.FixedNetwork.deployments", "IR.Auto.Batch.PairNetwork.deployments",
    "IR.Auto.Batch.PairHistory.Total.reentry", "IR.Auto.Batch.PairHistory.WithRoles.reentry",
    "IR.Auto.Batch.JournalReplay.stableRole", "IR.Auto.Batch.JournalReplay.afterSetup",
    "IR.Auto.Batch.JournalReplay.selectedNetwork",
    "IR.Auto.Coverage.StrictStep.exception", "IR.Auto.Coverage.StrictStep.noRevert",
    "IR.Auto.Coverage.Complete.progress", "IR.Auto.Coverage.StrictStep.progress",
    "IR.Auto.Batch.Timed.Extension.resumeWithPeers",
    "IR.Auto.Batch.Timed.Extension.switch", "IR.Auto.Batch.Timed.Extension.resume",
    "IR.Auto.Batch.Timed.Certified.totalWithRegistry", "IR.Auto.Coverage.SupportedSeries.pinned",
    "IR.Auto.FrameProof.Remote.Catalog.checked", "IR.Auto.FrameProof.Remote.Local.totalImage",
    "IR.Auto.FrameProof.Remote.TotalImage.scanned",
    "EVM.supported_step", "EVM.step_destination", "World.Execution.supported_extra",
    "World.Execution.extra_destination", "World.Execution.call_destination",
    "World.Execution.Coverage.jump", "World.Execution.Coverage.run_total",
    "World.Execution.Coverage.local_total", "World.Execution.Coverage.emptyInput_total",
    "World.Execution.Coverage.network_total", "World.Execution.Coverage.network_children",
    "World.Execution.Coverage.Direct.target", "World.Execution.Coverage.Direct.network",
    "World.Execution.Coverage.Direct.total",
    "World.Execution.Coverage.Reached.receipt", "World.Execution.Coverage.Descendant.receipt",
    "World.Execution.Coverage.Receipts.of_transition", "World.Execution.Coverage.Receipts.called",
    "World.Execution.Coverage.Receipts.children", "World.Execution.Coverage.Receipts.nested",
    "Proof.Bundle.Installed.total", "Proof.Bundle.Certified.execute",
    "World.Execution.Coverage.Network.of_catalog", "World.Execution.Coverage.Network.receipt",
    "World.Execution.Coverage.Network.of_observed", "IR.Auto.Batch.Timed.Certified.network",
    "IR.Auto.FrameProof.Remote.networkPeers.sound",
    "IR.Auto.FrameProof.Remote.Local.validate", "IR.Auto.FrameProof.Remote.Local.fromCatalog",
    "IR.Auto.FrameProof.Remote.Local.fromBytes",
    "IR.Auto.FrameProof.Remote.Local.tagged", "IR.Auto.FrameProof.Remote.Local.serves",
    "IR.Auto.FrameProof.Remote.Local.fromMethodBytes", "IR.Auto.Batch.Timed.Certified.totalWithInterfaces",
    "ThreePool.peerRequirements", "ThreePool.totalWithInterfaces",
    "ThreePool.localArguments", "IR.Auto.Batch.Timed.Certified.participantFrames",
    "IR.Auto.Batch.JournalReplay.foreignParticipants",
    "ThreePool.routed", "ThreePool.link", "CurveLP.mint", "CurveLP.burnFrom", "IR.Auto.Batch.Timed.Certified.totalWithRoles",
    "IR.Auto.Coverage.SupportedSeries.ofDependencies", "ThreePool.fixedPeers", "ThreePool.totalWithPeers",
    "IR.Auto.Batch.Timed.Certified.totalWithPeers", "IR.Auto.Coverage.Complete.totalHistory",
    "IR.Auto.Coverage.SupportedSeries.ofRegistry", "IR.Auto.Coverage.Classification.existsReceipt",
    "IR.Auto.FrameProof.Remote.Registry.supported", "IR.Auto.FrameProof.Remote.Receipt.total",
    "IR.Auto.FrameProof.Remote.Sequence.Receipt.total", "IR.Auto.Batch.Views.wireSizes",
    "DSL.Fixed.readWord.bound", "IR.Auto.Batch.Mixed.certify",
    "IR.GatedBucket.route", "IR.GatedBucket.cost_bound", "IR.GatedBucket.short",
    "IR.GatedLinear.route", "IR.GatedLinear.route1",
    "IR.Auto.Batch.Local.getterValues", "IR.Auto.Batch.Local.GetterValues.success",
    "IR.Auto.FrameProof.Remote.Local.afterFrame",
    "IR.Auto.Batch.Local.serveGetters", "IR.Auto.Batch.Timed.Certified.totalWithCatalog",
    "DSL.Fixed.Assumed.Starts.result", "IR.Auto.Batch.Timed.Certified.assumed",
    "IR.Auto.Batch.Timed.Certified.peerProperty", "IR.Auto.Batch.Local.certify", "IR.Auto.Coverage.Closed.ofStable", "IR.Auto.Preload.runtime",
    "IR.Auto.Update.certifySelected", "IR.Auto.Update.certify",
    "IR.Auto.Batch.Timed.Certified.total", "IR.Auto.Batch.Views.certify",
    "IR.Auto.Coverage.Classification.localReceipt", "IR.Auto.Coverage.StrictStep.sequenceReceipt",
    "IR.Auto.Coverage.Complete.sequenceReceipt", "IR.Auto.Coverage.StrictStep.sequenceException",
    "ThreePool.certified", "ThreePool.lifetime", "ThreePool.compiled",
    "ThreePool.Ready.transition", "ThreePool.Ready.closed", "ThreePool.Ready.history",
    "IR.Auto.Coverage.sourceHistory", "ThreePool.Words.maintained",
    "ThreePool.constructorVerified", "ThreePool.constructorBytes", "ThreePool.projection", "ThreePool.represents_iff",
    "ThreePool.Ready.supplied", "ThreePool.readyMethods",
    "DSL.Fixed.Preserves.run", "DSL.Fixed.Invariant.history",
    "ThreePool.initialized", "ThreePool.preserved", "ThreePool.reachable",
    "ThreePool.Ready.safe", "ThreePool.Ready.next",
    "IR.Auto.Coverage.verify", "IR.Auto.Coverage.Complete.dispatch", "ThreePool.complete", "ThreePool.dispatch",
    "IR.Auto.FrameProof.Remote.Sequence.receiptJoin", "ThreePool.depositPaths", "ThreePool.deposited",
    "ThreePool.selectors", "ThreePool.allTags", "ThreePool.sizes", "ThreePool.wired",
    "ThreePool.changePaths", "ThreePool.imbalancePaths", "ThreePool.unbalanced",
    "ThreePool.swapped",
    "ThreePool.tradeChecked", "ThreePool.tradeFormula", "ThreePool.tradePaths", "ThreePool.tradeOfMachine",
    "ThreePool.singleViewed", "ThreePool.singleRemoved",
    "ThreePool.singleWritePaths", "ThreePool.singleWriteOfMachine", "ThreePool.singleWriteRejected",
    "IR.Auto.FrameProof.Remote.Sequence.ofPair", "IR.Auto.FrameProof.Remote.paired",
    "ThreePool.estimated", "ThreePool.estimatePaths",
    "IR.Auto.FrameProof.Remote.branchStep", "IR.Auto.FrameProof.verifyAdd",
    "IR.Auto.FrameProof.verifySub", "IR.Auto.FrameProof.verifyDiv",
    "ThreePool.removal", "ThreePool.removePaths",
    "ThreePool.singleRejected", "ThreePool.singlePaths", "ThreePool.singleOfMachine",
    "IR.Auto.FrameProof.Remote.ofGuarded", "IR.Auto.FrameProof.Remote.arithmeticStep",
    "IR.Auto.FrameProof.Remote.flowAssoc", "IR.Auto.FrameProof.Remote.nextStep",
    "IR.Auto.FrameProof.verifyKernel", "IR.Auto.FrameProof.verifyMul",
    "ThreePool.virtual", "ThreePool.virtualPaths", "IR.Auto.FrameProof.Remote.Sequence.Handles.events",
    "IR.Auto.Offset.calculation_eq", "IR.Auto.Offset.routine_eq", "IR.Auto.Offset.readCall_eq",
    "IR.Auto.Offset.tokenCall_eq", "IR.Auto.FrameProof.Remote.viaWord",
    "IR.Auto.FrameProof.Remote.Sequence.viaWord", "IR.Auto.FrameProof.Remote.indexCases",
    "IR.Auto.FrameProof.Remote.deniedIndex", "IR.Auto.FrameProof.Remote.askStep", "IR.Auto.FrameProof.arithmeticDiv", "IR.Auto.FrameProof.arithmeticSub",
    "ThreePool.sequences", "IR.Auto.FrameProof.Remote.Sequence.Handles.result",
    "IR.Auto.FrameProof.Remote.Sequence.Handles.rollback", "IR.Auto.FrameProof.Remote.Sequence.Handles.missing",
    "IR.Auto.FrameProof.Remote.Through.path", "IR.Auto.FrameProof.Arithmetic.paths",
    "ThreePool.remotes", "IR.Auto.FrameProof.Chain.sound", "IR.Auto.FrameProof.Chain.agrees",
    "IR.Auto.FrameProof.Chain.probe_sound", "IR.Auto.FrameProof.Chain.counterexample",
    "IR.Auto.FrameProof.Kernel.resume", "World.Execution.AbiCall.Site.execute",
    "IR.Auto.FrameProof.Remote.Token.Site.execute", "IR.Auto.FrameProof.Remote.Token.Site.fold",
    "DSL.Ledger.Journal.Series.fromGenesis", "Proof.Ledger.Package.accounting",
    "Proof.Ledger.Package.observed", "DSL.Ledger.Journal.explains",
    "IR.Checked.Update.sound", "IR.Checked.Update.cut", "IR.Checked.Update.certify",
    "IR.Checked.Pipeline.execute", "IR.Checked.Pipeline.certify",
    "IR.Checked.Loop.execute", "IR.Checked.Solver.certify", "Proof.Ledger.runtime",
    "Proof.Ledger.Package.installed", "Proof.Ledger.certify", "DSL.Ledger.Condition.execute",
    "DSL.Ledger.admits_iff", "IR.Ledger.Policy.path", "IR.Ledger.Table.refuse",
    "IR.Auto.FrameProof.Remote.certify", "IR.Auto.FrameProof.Remote.Handles.result",
    "IR.Auto.FrameProof.Remote.Handles.missing", "IR.Auto.FrameProof.Remote.Handles.rollback",
    "DSL.Examples.Stable.Priced.separated", "DSL.Examples.Stable.Journal.noRoundTrip",
    "DSL.Examples.Stable.Journal.lossA", "DSL.Examples.Stable.Journal.accounting",
    "DSL.Examples.Stable.History.noReturn", "DSL.Examples.Stable.Triangle.issued",
    "DSL.Examples.Stable.Triangle.cycle", "DSL.Examples.Stable.Triangle.loss",
    "Flash.Anvil.scenario", "Flash.Anvil.Replay.final", "Flash.Anvil.history", "Flash.Anvil.future",
    "World.Execution.step_timestamp", "World.Execution.step_selfbalance",
    "IR.Bucket.gated", "IR.Bucket.cost_bound", "IR.Bucket.selected", "IR.Bucket.unique",
    "IR.Bucket.short", "IR.Bucket.denied", "IR.Bucket.empty", "Examples.ExchangeRouter.dispatch",
    "Examples.ThreePoolRouter.dispatch", "Examples.ExchangeRouter.wired", "Examples.ThreePoolRouter.wired",
    "DSL.Exchange.quote_iff", "DSL.Exchange.quote_ambient", "DSL.Exchange.quote_exec",
    "DSL.Exchange.arithmetic", "DSL.Exchange.factoryAddress_iff", "DSL.Exchange.tokenAddress_iff",
    "DSL.Exchange.setup_iff", "DSL.Exchange.no_second_setup", "DSL.Exchange.installed_ledger",
    "DSL.Exchange.transfer_iff", "DSL.Exchange.transferFrom_iff", "DSL.Exchange.approve_iff",
    "DSL.Exchange.view_iff", "DSL.Exchange.view_live_iff",
    "DSL.Exchange.valid", "DSL.Exchange.includes", "DSL.Exchange.lpIncludes", "DSL.Exchange.translated",
    "World.Execution.Gate.staticRun", "World.Execution.Gate.externalCall",
    "World.Execution.Gate.Covered.observations", "World.Execution.Gate.Covered.resumeLedger",
    "World.Execution.Gate.Covered.stillHeld", "World.Execution.Gate.Interval.trans",
    "World.Execution.Gate.Interval.trace", "World.Execution.Gate.balanceSnapshot",
    "World.Execution.Gate.balanceBoundary", "World.Execution.Gate.transferBoundary",
    "World.Execution.StaticRead.Site.checked", "World.Execution.StaticRead.site", "World.Execution.Send.site",
    "Exchange.Factory.message", "Exchange.Factory.replay", "Exchange.Factory.checked",
    "Exchange.Payment.entered", "Exchange.Payment.declined", "Exchange.Payment.forbidden",
    "DSL.Exchange.Full.Trade.admits_iff", "Exchange.Trade.direct",
    "Exchange.Liquidity.add", "Exchange.Liquidity.remove",
    "Exchange.history", "Exchange.lifetime", "Exchange.emptyCode", "Exchange.Known.available",
    "Exchange.Matches.total", "Exchange.Matches.progress", "Exchange.QuoteFrame.same",
    "Exchange.LocalFrame.retained", "World.Execution.Gate.Installed.run_locked",
    "World.Execution.Gate.Installed.run_open", "World.Execution.Gate.Acquire.path_rw",
    "World.Execution.Gate.Release.path_rw", "World.Execution.Gate.restored",
    "Exchange.runtime", "Exchange.quoteFrame", "Exchange.specifies", "Exchange.observedRequest",
    "Exchange.zeroSpec", "Exchange.observedSpec", "Exchange.live", "Exchange.initialLedger", "Exchange.atCall",
    "Exchange.Answer.fee_bound", "Exchange.Answer.response", "Exchange.Answer.admits", "Exchange.Answer.finish",
    "Exchange.Answer.declined", "Exchange.priced", "Exchange.readCaps", "Exchange.linked",
    "World.Execution.StaticRead.Site.execute", "World.Execution.Stipend.effects", "World.Execution.Send.Site.checked",
    "World.Execution.Send.effects", "World.Execution.Send.balances", "World.Execution.Send.conserved",
    "World.Execution.Transfer.Site.execute", "World.Execution.Transfer.accepted_iff",
    "World.Execution.Transfer.rollback", "World.Execution.Transfer.static", "World.Execution.logs_prefix",
    "World.Execution.Transfer.logs", "Token.Fixed.transferCall", "Token.Fixed.TransferReport.accepted_iff",
    "Token.Fixed.TransferReport.preserves", "Token.Fixed.TransferReport.frame", "Token.Fixed.TransferReport.other",
    "Token.Fixed.Attached.cell", "Token.Fixed.Attached.balance", "Token.Fixed.Attached.allowance",
    "Token.Fixed.Attached.repeat", "Token.Fixed.Portfolio.execute", "Token.Fixed.Portfolio.read",
    "DSL.Exchange.Full.Liquidity.add_iff", "DSL.Exchange.Full.Liquidity.remove_iff",
    "DSL.Exchange.Full.Liquidity.issue_iff", "DSL.Exchange.Full.Liquidity.redeem_iff",
    "DSL.Exchange.Valid.mint", "DSL.Exchange.Valid.burn",
    "Exchange.preparedSite", "Exchange.preparationBound", "Exchange.prepare", "Exchange.encodeAndLoad",
    "Exchange.localFrame", "Exchange.refused", "World.Execution.localReceipt", "World.Execution.localException",
    "Exchange.Proportion.run", "Exchange.Proportion.addLiquidity_eq", "Exchange.Proportion.removeLiquidity_eq",
    "Token.Fixed.balanceOf", "Token.Fixed.literalBalanceOf", "Token.Fixed.literalBudgets", "Token.Fixed.BalanceRead.resolve",
    "DSL.Service.Network.Edge.isolated", "DSL.Service.Network.Edge.rollback", "DSL.Service.Network.Edge.static",
    "IR.ServiceRoute.edge_iff", "IR.ServiceRoute.agrees", "Exchange.Service.decodes", "Exchange.Service.Full.same",
    "Exchange.Service.Full.linked", "Exchange.Service.Full.decodes", "Exchange.Service.Full.enter",
    "Exchange.Service.Full.invalid", "Exchange.Service.Full.receive", "Exchange.Service.Full.peer",
    "Exchange.queryStart", "Exchange.zeroQuote", "Exchange.quoteSpec", "World.Execution.Balance.Site.execute",
    "World.Execution.Balance.ledger", "World.Execution.eval_storage", "World.Execution.eval_enter",
    "EVM.Storage.logFour", "EVM.Storage.logThree", "Market.ethPaid", "Market.Direct.tokenPaid",
    "DSL.Service.Program.noValue", "DSL.Service.Program.refused", "Market.Operation.payment",
    "Market.nonpayable", "Market.admission", "Market.Denied.agrees", "Market.Ready.base", "Market.Ready.rejects",
    "Market.Allowed.base", "Market.Allowed.liquidity", "Market.Allowed.direct", "Market.Allowed.routed",
    "IR.Auto.ServiceReplay.ServiceRoots.LocalInputs.execute",
    "IR.Auto.ServiceReplay.ServiceRoots.LocalInputs.executeBudgeted", "Market.Replay.Book.participants",
    "IR.Auto.TokenPeers.Backed.query", "Market.Replay.Next.priced",
    "Market.Exact.Closed.query", "Market.Exact.Closed.transfer", "Market.Exact.Closed.send",
    "EVM.fixedBill_sound", "World.Execution.Coverage.fixedReceipt", "World.Execution.Coverage.staticInput_total",
    "IR.Auto.ReadWord.sound", "World.Execution.Coverage.staticRead_total",
    "Market.Exact.Closed.registry", "Market.Liquidity.closed", "Market.Replay.Next.positions",
    "Market.Direct.closed", "Market.Replay.Next.transfers",
    "Market.Exact.Sufficient.query_sound", "Market.Exact.Sufficient.transfer_sound",
    "Market.Exact.Sufficient.send_sound",
    "Market.Exact.Sufficient.transferReverted_sound", "Market.Exact.Sufficient.sendReverted_sound",
    "Market.Direct.Order.checked", "Market.Direct.Buy.checked", "Market.Replay.Next.purchases",
    "Market.Direct.Sell.checked", "Market.Replay.Next.sales",
    "Market.Replay.Next.Expectation.confirmed", "Market.Replay.Next.changes",
    "World.Execution.Coverage.Suffix.total", "Market.Replay.Next.routed",
    "IR.Auto.ServiceReplay.Series.Covers.orElse", "IR.Auto.ServiceReplay.Series.Sound.definite",
    "IR.Auto.ServiceReplay.Series.Progress.schedule", "IR.Auto.ServiceReplay.Series.Scheduled.ran",
    "Market.Replay.Next.schedule", "Market.Replay.Next.AfterPrefixesAt.schedule",
    "Market.NetworkHistories.Deployed.schedule", "Market.NetworkHistories.Deployed.covered",
    "IR.Auto.ServiceReplay.Series.Scheduled.records", "Market.Replay.Next.Schedule.covered",
    "Market.Replay.Book.checkFrames.covers", "Market.Replay.Book.participantsAt",
    "Market.Replay.Next.partition", "Market.Replay.Next.quote_defined", "Market.Replay.Next.definite",
    "Market.Replay.Next.predict", "Market.Replay.Next.direct", "Market.Replay.Next.afterPrefixesAt",
    "Market.Replay.fundingCheck.sound", "Market.NetworkHistories.deployed",
    "Market.delivery", "Market.Delivery.networks", "Market.runtime", "Market.lifetime", "Market.Conforms.advances", "Market.iterate",
    "Market.Ready.trades", "Market.Ready.receiver", "Market.Ready.routed", "Market.Ready.liquidity",
    "Market.checkedFrame", "Market.Ready.metered", "Market.Direct.exact", "Market.Direct.checked", "Market.Direct.admits_iff", "Market.Route.checked", "Market.Route.admits_iff",
    "Market.Liquidity.addLiquidity", "Market.Liquidity.removeLiquidity",
    "Market.Exact.find", "Market.Route.certified", "Market.Route.exactResult",
    "Market.Route.body", "Market.Route.factory", "Market.Route.resolve", "Market.Direct.launched",
    "Market.Direct.Checks.priced", "Market.Direct.Checks.settle", "Market.Direct.Checks.collectTokens",
    "Market.Direct.Checks.pay", "Market.Direct.Checks.send", "Market.Direct.Checks.refunding",
    "Market.Quote.Agreement.preserved", "Market.BaseAgreement.advances", "Market.Denied.advances",
    "Market.lockedAdvance", "Market.Settled.advances", "Market.Direct.Handles.settled",
    "Market.Route.Handles.settled", "Market.Exact.call", "Market.Exact.payment", "Market.Exact.read",
    "Market.Direct.Checks.beginTrade", "Market.Direct.Checks.query",
    "Market.invalid", "Market.Direct.malformed", "Market.selection", "Market.Operation.unique", "Market.Operation.table", "Market.Operation.surface",
    "Market.Operation.Hit.named", "Market.Operation.Hit.invalid", "Market.refusedAt",
    "Market.Liquidity.decode_iff", "Market.Direct.Arm.decode_iff", "Market.Route.Kind.decode_iff",
    "Market.Liquidity.collectReceipt", "Market.Liquidity.refundReceipt", "Market.Liquidity.factoryReceipt",
    "Market.Liquidity.queryReceipt", "Market.Liquidity.depositReceipt", "Market.Liquidity.withdrawReceipt",
    "Market.Liquidity.openingReceipt", "Market.Liquidity.addingReceipt", "Market.Liquidity.closingReceipt",
    "Market.Direct.queryCall", "Market.Direct.sendEther", "Market.Direct.takeTokens", "Market.Direct.sendTokens",
    "Market.Route.entry", "Market.Route.inactive", "Market.Route.readOnly", "Market.Route.purchased_check",
    "Market.Route.deliver", "Market.Route.collectInput", "Market.Route.collectOutput",
    "Market.Liquidity.addDone", "Market.Liquidity.removeDone", "Market.Liquidity.Handles.head",
    "Market.Liquidity.firstCommit", "Market.Liquidity.moreCommit", "Market.Liquidity.burnCommit",
    "Market.Liquidity.checkedAdd", "Market.Liquidity.checkedRemove", "Market.Liquidity.collect",
    "Market.Liquidity.payout", "Market.Liquidity.send", "Market.Liquidity.Resized.preserves",
    "Market.Direct.quoted", "Market.Direct.Arm.clean_iff", "Market.Direct.Reaches.guarded",
    "IR.Auto.ServiceQuotes.Certificate.execution", "IR.Auto.ServiceTrades.Certificate.execution",
    "IR.Auto.ServiceRoutes.Certificate.execution", "IR.Auto.ServiceReplay.Admission.blocked",
    "IR.Auto.Rollback.tree", "IR.Auto.Rollback.afterChild",
    "IR.Auto.ServiceReplay.Decoding.safety", "IR.Auto.ServiceReplay.Early.certify",
    "IR.Auto.ServiceReplay.BranchGuard.certify",
    "IR.Auto.ServiceReplay.BranchGuard.reject",
    "Market.Replay.Checked.liquidityRefused",
    "DSL.Service.Conjunction.failsOnPath", "IR.Auto.ServiceReplay.RejectedAt.decoded",
    "DSL.Service.Conjunction.fails", "Market.Replay.Stages.early",
    "IR.Auto.ServicePeerPayment.Certificate.eval", "IR.Auto.ServicePeerPayment.Certificate.blocked",
    "IR.Auto.ServicePeerPayment.Certificate.complete", "IR.Auto.ServiceCharge.Certificate.routedComplete",
    "IR.Auto.ServicePayout.Certificate.refundThenChecked", "IR.Auto.ServiceReceipt.refund",
    "IR.Auto.ServicePriceInputs.Certificate.direct", "IR.Auto.ServiceSettlement.Certificate.trade",
    "IR.Auto.ServiceDirectEth.Certificate.run", "IR.Auto.ServiceSettlement.Certificate.run",
    "IR.Auto.ServiceReceipt.link", "IR.Auto.ServiceReceipt.payout", "IR.Auto.ServiceReceipt.issue",
    "IR.Auto.ServiceSeed.Certificate.eval", "IR.Auto.ServiceSeed.Certificate.blocked",
    "IR.Auto.ServicePriceLimits.matchesTrade", "IR.Auto.ServiceTradeEntry.Arguments.agree",
    "IR.Auto.ServiceReplay.Certificate.dispatch", "IR.Auto.ServiceReserve.Certificate.history",
    "IR.Auto.ServiceQuotes.Execution.history", "IR.Auto.ServiceQuoteResult.readReserve_success",
    "IR.Auto.ServiceQuotes.Execution.funded", "IR.Auto.ServiceQuotes.Execution.fundedAll",
    "IR.Auto.ServiceQuotes.Execution.unpriced",
    "IR.Auto.ServiceReplay.TimedPath.first", "IR.Auto.ServiceReplay.TimedPath.fork",
    "IR.Auto.ServiceReplay.TimedPath.forget", "IR.Auto.ServiceSettlement.Certificate.funded",
    "IR.Auto.ServiceReplay.TimedPath.fundedMax", "IR.Auto.ServiceTradeEntry.timedPrefix",
    "IR.Auto.ServiceReplay.Admission.timed", "IR.Auto.ServiceRoutes.timedPrefix",
    "IR.Auto.ServiceRoutes.pricedAt.forget",
    "IR.Auto.ServiceReplay.TimedPath.meter", "IR.Auto.ServiceRouteSettlement.cappedPaths",
    "IR.Auto.ServiceRouteGas.input", "IR.Auto.ServiceRouteGas.output",
    "IR.Auto.ServiceRouteGas.Budgets.bounded", "IR.Auto.ServiceRouteGas.selectedPeer",
    "IR.Auto.ServiceRouteGas.unmetered", "IR.Auto.ServiceRoutes.frameFunded",
    "Market.Replay.Stages.routeFunding", "Market.Replay.Checked.routeFunding",
    "Market.Replay.Stages.liquidityFunding", "Market.Replay.Checked.liquidityFunding",
    "IR.Auto.ServiceLiquidityEntry.fundRead", "IR.Auto.ServiceLiquidityEntry.Method.covers",
    "IR.Auto.ServiceLiquidityGas.addResult", "IR.Auto.ServiceLiquidityGas.removeResult",
    "IR.Auto.ServiceTradeEntry.continuationFunded", "IR.Auto.ServiceTradeEntry.frameFunded",
    "IR.Auto.ServiceQuotes.queryCold", "IR.Auto.ServiceSwapGas.underQuery",
    "IR.Auto.ServicePeerGas.funded", "IR.Auto.ServicePeerGas.policy_bounded",
    "IR.Auto.ServiceStaticGas.underInvoke", "IR.Auto.ServiceStaticGas.underSearch",
    "IR.Auto.ServiceStaticGas.underOutput",
    "IR.Auto.ServicePayout.invokeThen_success", "IR.Auto.ServicePayEth.sendThen_success",
    "IR.Auto.ServicePaymentResult.sent", "IR.Auto.ServicePaymentResult.transferred",
    "IR.Auto.ServiceLPResult.certify", "IR.Auto.ServiceLPResult.Settlements.more",
    "IR.Auto.ServiceLPResult.Settlements.burn", "IR.Auto.ServiceLPResult.Settlements.add",
    "IR.Auto.ServiceLPResult.Settlements.remove",
    "IR.Auto.ServiceReplay.Entered.resume", "IR.Auto.ServiceReserve.Checked.failure",
    "IR.Auto.ServiceQuoteResult.readReserve_cases", "IR.Auto.ServiceReserveHistory.Failure.step",
    "IR.Auto.ServicePriceDenial.answered", "IR.Auto.ServicePriceDenial.priced_denied",
    "IR.Auto.ServiceRouteSource.Arguments.failedLookup", "IR.Auto.ServiceRouteRefusal.Source.lookupReceipt",
    "IR.Auto.ServiceRouteSource.Arguments.resolution", "IR.Auto.ServiceRouteRefusal.certify",
    "DSL.Exchange.Full.Trade.priceCases", "DSL.Exchange.Full.Trade.priceDenied",
    "IR.Auto.ServiceFirstRead.resume", "IR.Auto.ServiceRouteModel.limitWords", "IR.Auto.ServiceSourceSteps.limitCases",
    "IR.Auto.ServiceFirstRead.ReserveStop.query", "IR.Auto.ServiceFirstRead.ReserveStop.reads",
    "IR.Auto.ServiceFirstRead.initial.replay", "IR.Auto.ServiceRouteRefusal.reserveDenied",
    "IR.Auto.ServiceFirstRead.Failed.replay", "IR.Auto.ServiceFirstRead.Failed.reads",
    "IR.Auto.ServiceFirstRead.Returned.resume", "IR.Auto.ServiceFirstRead.Returned.reserveFailure",
    "IR.Auto.ServiceFirstRead.Returned.reads", "IR.Auto.ServiceFirstRead.Attempt.replay",
    "IR.Auto.ServiceFirstRead.Attempt.reads",
    "IR.Auto.ServiceSourceSteps.readFailed", "IR.Auto.ServiceRouteRefusal.Source.failedRead",
    "IR.Auto.ServiceRouteRefusal.Reached.readFailures",
    "Market.Replay.Checked.routedRefusals", "Market.Replay.Required.routedRefusals",
    "IR.Auto.Visits.cut", "IR.Auto.ServiceRoutePrice.History.visit", "IR.Auto.ServiceCharge.Refusal.checked",
    "IR.Auto.ServiceCollection.reflect", "IR.Auto.ServiceCollection.checked", "IR.Auto.ServiceCollection.certify",
    "IR.Auto.ServiceCharge.funded", "IR.Auto.ServiceCharge.Returned.resume", "IR.Auto.CallWord.Refusal.checked",
    "IR.Auto.ServicePeerPayment.Certificate.refusals", "IR.Auto.ServiceCollection.peerRefused",
    "IR.Auto.ServicePayout.reverted", "IR.Auto.ServiceCharge.reverted", "IR.Auto.CallWord.reverted",
    "IR.Auto.ServicePeerPayment.Certificate.reverts", "IR.Auto.ServiceCollection.Check.reverted",
    "IR.Auto.ServiceFirstRead.blockReverted", "IR.Auto.ServiceFirstRead.reverted",
    "IR.Auto.ServiceRouteRefusal.Guarded.reverted", "IR.Auto.ServiceCollection.reverted",
    "IR.Auto.ServiceAttempt.Trace.blocked", "Market.Replay.Checked.routedCollection",
    "IR.Auto.ServicePriceDenial.denied", "IR.Auto.ServiceTradeRefusal.certify",
    "IR.Auto.ServiceReplay.Entered.success", "IR.Auto.ServiceQuoteResult.outcome_success",
    "IR.Auto.ServicePaymentResult.send_paid", "IR.Auto.ServicePaymentResult.invoke_paid",
    "IR.Auto.ServiceSettlement.settle_success", "IR.Auto.ServiceSettlement.Certificate.deliver",
    "IR.Auto.ServiceTradeEntry.Certificate.pricing", "IR.Auto.ServiceTradeHistory.reduce",
    "IR.Auto.ServiceTradeHistory.Reduced.admits", "IR.Auto.ServiceTradeHistory.Reduced.execute",
    "IR.Auto.ServiceTradeEntry.certify", "Market.Replay.Stages.verify",
    "Market.Replay.Checked.directPreserved", "Market.Replay.Checked.routedPreserved",
    "IR.Auto.ServiceReplay.Audit.successfulAt", "IR.Auto.ServiceReplay.Audit.revertAt",
    "IR.Auto.ServiceReplay.Protection.matched",
    "IR.Auto.ServiceReplay.Safety.revertRule", "IR.Auto.ServiceReplay.FromCreation.reverts",
    "IR.Auto.ServiceReplay.Decoding.deniedFunded",
    "IR.Auto.ServiceReplay.FromCreation.funded", "Market.Replay.Checked.callFunded",
    "IR.Auto.ServiceInteractionProbe.probe_sound", "IR.Auto.ServiceInteractionProbe.Rejected.sound",
    "IR.Auto.ServiceReadResult.accepted", "IR.Auto.ServiceInteractionProbe.receipts",
    "Market.Replay.Applied.interactions", "Market.Replay.Applied.accepted",
    "World.Execution.Transfer.copiedWord",
    "IR.Auto.ServiceLocalRefusal.Handler.notTrue",
    "IR.Auto.FrameSearch.sound", "IR.Auto.ServiceLocalRefusal.Covers.childProbe_sound",
    "IR.Auto.ServiceLocalRefusal.rejects",
    "IR.Auto.ServiceLocalRefusal.Covers.returned",
    "IR.Auto.ServiceLocalRefusal.Covers.failedChild",
    "Market.Replay.Checked.childRejections",
    "IR.Auto.CallAbort.complete", "IR.Auto.CallAbort.opcode_iff", "IR.Auto.CallAbort.aborts",
    "IR.Auto.CallAbort.inferred", "IR.Auto.CallAbort.probe_sound", "IR.Auto.CallAbort.At.sound",
    "Market.Replay.Checked.callAborts",
    "IR.Auto.FrameAbort.gas_independent", "IR.Auto.FrameAbort.precise", "IR.Auto.FrameAbort.unsupported",
    "IR.Auto.FrameAbort.probe_sound", "IR.Auto.FrameAbort.rollback", "IR.Auto.FrameAbort.complete",
    "Market.Replay.Checked.fundedFrame", "Market.Replay.Checked.frameAborts",
    "Market.Replay.Checked.interactionFailures",
    "Market.Replay.Checked.localRefusals", "Market.Replay.Checked.coveredCalls",
    "IR.Auto.InstructionScan.reached", "IR.Auto.InstructionScan.reachedBlock",
    "IR.Auto.InstructionScan.Direct.reached", "IR.Auto.InstructionScan.reachedImage",
    "IR.Auto.FrameSupport.precise", "IR.Auto.FrameSupport.missing_iff", "IR.Auto.FrameSupport.covers",
    "IR.Auto.FrameSupport.external", "IR.Auto.FrameSupport.leaf", "IR.Auto.FrameSupport.images",
    "IR.Auto.CallTargets.target", "IR.Auto.CallTargets.included", "IR.Auto.CallTargets.total", "IR.Auto.CallTargets.execute",
    "IR.Auto.ServiceLocalRefusal.covers",
    "IR.Auto.StackLimit.reached", "IR.Auto.StackLimit.refused", "IR.Auto.StackLimit.returned",
    "World.Execution.Transfer.Guard.rejects",
    "IR.Auto.ServiceLocalRefusal.Covers.refused", "IR.Auto.ServiceLocalRefusal.Refused.sound",
    "IR.Auto.ServiceReplay.play_total", "IR.Auto.ServiceReplay.FromCreation.play_total",
    "IR.Auto.ServiceReplay.driveJournal_total", "IR.Auto.ServiceReplay.Request.installed",
    "IR.Auto.ServiceReplay.Eligible.toReady", "IR.Auto.ServiceReplay.Sufficient.images",
    "IR.Auto.ServiceReplay.FromCreation.activate", "IR.Auto.ServiceQuotes.quoteTotal",
    "Market.Replay.Checked.inputTotal", "Market.Replay.Checked.policyChildren", "Market.Replay.Checked.detected", "Market.Replay.Checked.active",
    "World.Execution.Coverage.Network.of_images", "World.Execution.Coverage.Network.of_map",
    "Market.Replay.keysOk.sound", "Market.Replay.admitsFrame.sound", "IR.Auto.ServiceReplay.preflight.sound",
    "Market.Replay.keysOk.conflict", "Market.Replay.poolKeys.conflict", "Market.Replay.ambientOK.sound",
    "IR.Auto.ServiceReplay.ServiceRoots.Checks.member", "IR.Auto.ServiceReplay.ServiceRoots.Checks.scan.sound",
    "Market.Replay.Witness.verifyBatch", "Market.Replay.Checked.verified", "Market.Replay.Certified.verified",
    "Market.Replay.Checked.replay", "Market.Replay.Checked.replayTokens",
    "IR.Auto.ServiceReplay.collect.sound", "IR.Auto.ServiceReplay.link", "World.Execution.LeafSpec.watch",
    "IR.Auto.SlotIndex.sound", "IR.Auto.SlotIndex.conflict",
    "IR.Auto.SlotIndex.mem_unique", "IR.Auto.SlotIndex.validate.sound",
    "IR.Auto.TokenPeers.separate.conflict",
    "IR.Auto.Batch.Timed.Calls.Forecast.aligned.sound",
    "IR.Auto.TokenSeed.Seed.reachable", "IR.Auto.TokenPeers.check.sound", "IR.Auto.TokenPeers.separate.sound",
    "IR.Auto.TokenReceipts.executed", "IR.Auto.TokenReceipts.descendant", "IR.Auto.TokenReceipts.rejected",
    "IR.Auto.TokenReceipts.decode_eq_some", "IR.Auto.TokenReceipts.decode_eq_none",
    "World.Execution.Coverage.Probe.of_drive", "World.Execution.Coverage.Probe.total", "World.Execution.Coverage.Probe.children",
    "IR.Auto.ServiceReplay.play_frames", "IR.Auto.ServiceReplay.play_length",
    "IR.Auto.ServiceReplay.FromCreation.execute", "IR.Auto.ServiceReplay.FromCreation.executeJournal",
    "IR.Auto.ServiceReplay.Audit.receipts", "Market.Replay.Checked.journal",
    "Market.Replay.Checked.execution", "Market.Replay.Required.execution", "Market.Replay.Required.certify",
    "Market.Replay.Checked.fundedHistory", "Market.Replay.Required.fundedHistory",
    "IR.Auto.ServiceReplay.SourceRevert.blocked", "IR.Auto.ServiceReplay.Rejected.sourceRevert",
    "IR.Auto.ServiceReplay.localRevert", "Market.Replay.Checked.localCalls",
    "DSL.Service.Program.inheritedRevert", "IR.Auto.ServiceQuotes.receipt_reverted",
    "Market.Replay.Checked.quoteRevert", "IR.Auto.ServiceQuoteResult.readReserve_reverted",
    "IR.Auto.ServiceTradeRefusal.Source.reverted", "IR.Auto.ServiceSettlement.settle_reverted",
    "IR.Auto.ServicePaymentResult.sendRevert", "IR.Auto.ServicePaymentResult.transferRevert",
    "IR.Auto.ServiceLPResult.issue_reverted", "IR.Auto.ServiceLPResult.redeem_reverted",
    "IR.Auto.ServiceReplay.RejectedAt.sourceRevert", "Market.Replay.Checked.liquidityRevert",
    "IR.Auto.ServiceLiquidityEntry.seedDeclined", "IR.Auto.ServiceLiquidityEntry.ReadResult.declined",
    "IR.Auto.ServiceLiquidityEntry.pricedDeclined", "IR.Auto.ServiceLiquidityEntry.provisionalDeclined",
    "IR.Auto.ServiceLiquidityEntry.addDeclined", "IR.Auto.ServiceLiquidityEntry.removeDeclined",
    "Market.LiquidityTerms.seedAll", "Market.LiquidityTerms.addAll", "Market.LiquidityTerms.removeAll",
    "IR.Auto.ServiceLimits.entry_admits_iff", "Market.Replay.LPGuards.passed",
    "Market.Replay.Checked.classifiedRule", "Market.Replay.Required.classifiedHistory",
    "IR.Auto.ServiceReplay.Returned.inherited",
    "IR.Auto.ServiceReplay.ClassifiedAt.protected",
    "Market.Replay.Applied.protected",
    "Market.Replay.Required.protectedHistory",
    "Market.Replay.LPAccounting.blocked",
    "Market.Replay.Checked.select",
    "IR.Auto.ServiceQuotes.receipt_success",
    "IR.Auto.ServiceReplay.Audit.entryAt",
    "IR.Auto.ServiceReplay.noLocalCalls",
    "IR.Auto.ServiceReplay.FromCreation.allOutcomes",
    "IR.Auto.ServiceQuotes.assessment_observed",
    "IR.Auto.ServiceQuotes.receipt_protected",
    "IR.Auto.Observations.Safe.extend",
    "IR.Auto.Observations.entered",
    "IR.Auto.Observations.query",
    "IR.Auto.Observations.transfer",
    "IR.Auto.Observations.send",
    "IR.Auto.Observations.reserve",
    "IR.Auto.Observations.priced",
    "IR.Auto.Observations.settled",
    "IR.Auto.Observations.trade",
    "IR.Auto.Observations.low", "IR.Auto.Observations.wordReply",
    "IR.Auto.Observations.installed", "IR.Auto.Observations.staticChild",
    "IR.Auto.Observations.staticWord", "IR.Auto.Observations.callWord",
    "IR.Auto.Observations.search", "IR.Auto.Observations.resume",
    "IR.Auto.Observations.route", "IR.Auto.Observations.routePrice",
    "IR.Auto.Observations.routeReserve", "IR.Auto.Observations.input",
    "IR.Auto.Observations.fromPeer", "IR.Auto.Observations.output",
    "IR.Auto.Observations.paidPeer", "IR.Auto.Observations.routedSettlement",
    "IR.Auto.Observations.storage", "IR.Auto.Observations.provisional",
    "IR.Auto.Observations.quoted", "IR.Auto.Observations.checkedRead",
    "IR.Auto.Observations.seedReply", "IR.Auto.Observations.seedInvoke",
    "IR.Auto.Observations.seedOutcome", "IR.Auto.Observations.liquidity",
    "IR.Auto.Observations.charge", "IR.Auto.Observations.payToken",
    "IR.Auto.Observations.completed",
    "Market.Replay.Checked.selected",
    "Market.Replay.Checked.allOutcomes",
    "Market.Replay.Applied.returnBytes",
    "Market.Replay.Applied.result",
    "Market.Replay.Checked.liquidityReturned",
    "Market.Replay.LPReceipt.returned",
    "IR.Auto.ServiceLimits.entry_admits",
    "IR.Auto.ServiceLimits.run_tests",
    "IR.Auto.ServiceLimits.run_ask_returned",
    "IR.Auto.ServiceLimits.inScope.decoded",
    "IR.Auto.ServiceRouteSource.Reads.firstFits",
    "Market.Replay.AdmittedLP.guards",
    "DSL.Service.PrefixEquiv.execute", "DSL.Exchange.Full.Liquidity.Term.Floor.accepts",
    "Market.Liquidity.Replay.elaborated", "Market.Liquidity.Replay.Source.bounded",
    "Market.LiquidityTerms.add",
    "Market.LiquidityTerms.seed",
    "Market.LiquidityTerms.remove",
    "Market.Replay.SwapResult.blocked",
    "Market.Replay.LPReceipt.blocked",
    "Market.Replay.Checked.liquidityResult",
    "Market.Replay.Checked.stateHistory",
    "Market.Replay.Checked.deliver", "DSL.Exchange.Full.Sources.translation",
    "IR.Auto.ServiceFirstIssue.eval", "IR.Auto.ServiceFirstIssue.continued",
    "IR.Auto.ServiceSeed.response", "IR.Auto.ServiceSeed.Certificate.charge",
    "IR.Auto.ServiceLiquidityEntry.Paths.refused",
    "IR.Auto.ServiceReplay.Admission.named", "IR.Auto.ServiceLiquidityEntry.Paths.frameFunded",
    "IR.Auto.ServiceLiquidityEntry.Resolved.funded",
    "IR.Auto.ServiceLiquidityEntry.enter", "IR.Auto.ServiceLiquidityPay.Certificate.run",
    "IR.Auto.ServiceLiquidityPay.Certificate.bound",
    "IR.Auto.ServiceLiquidityGas.seedEval", "IR.Auto.ServiceLiquidityGas.issueEval",
    "IR.Auto.ServiceLiquidityGas.redeemEval", "IR.Auto.ServiceLiquidityGas.provisional",
    "IR.Auto.ServiceCharge.Certificate.eval", "IR.Auto.ServiceCharge.Certificate.bound",
    "IR.Auto.ServiceCharge.Certificate.returned", "IR.Auto.ServiceCharge.Certificate.routed",
    "IR.Auto.ServiceProportion.execute", "IR.Auto.ServiceReserve.Checked.eval", "IR.Auto.ServiceReserve.Checked.blocked",
    "IR.Auto.ServiceLiquidityLogs.Certificate.issue", "IR.Auto.ServiceLiquidityLogs.Certificate.remove",
    "IR.Auto.ServiceCompletion.Certificate.eth", "IR.Auto.ServiceCompletion.Certificate.token",
    "IR.Auto.ServiceLPSettlement.proceed", "IR.Auto.ServiceLPSettlement.commit",
    "IR.Auto.ServiceRedemption.certify", "IR.Auto.ServiceMoreIssue.certify", "IR.Auto.ServiceRouteSettlement.eval",
    "IR.Auto.ServiceRedemption.certifyAt", "IR.Auto.ServiceMoreIssue.certifyAt",
    "IR.Auto.continueRead", "IR.Auto.ServiceLiquidityEntry.Execution.history",
    "IR.Auto.ServiceLiquidityEntry.Certificate.resolution", "IR.Auto.ServiceLiquidityEntry.Resolution.execute",
    "IR.Auto.ServiceRoutes.Resolution.source", "IR.Auto.ServiceRouteSource.Arguments.agree",
    "IR.Auto.StaticWord.invoke_success", "IR.Auto.ServiceRoutePrice.Certificate.history",
    "IR.Auto.ServiceRouteSource.Pricing.history", "IR.Auto.ServiceRouteSource.Reads.blocked",
    "IR.Auto.ServiceRouteSource.Arguments.operands", "IR.Auto.ServiceRouteSource.Certificate.pricing",
    "IR.Auto.ServiceRoutes.Execution.resolve", "Market.Replay.Stages.route",
    "IR.Auto.ServiceSourceSteps.read", "IR.Auto.ServiceSourceSteps.limits",
    "IR.Auto.ServicePriceStep.advance", "IR.Auto.protect_success",
    "IR.Auto.ServiceRoutes.Resolution.success", "IR.Auto.ServiceRoutePrice.History.follow",
    "IR.Auto.ServiceRouteSettlement.settle_success", "IR.Auto.ServiceCallWordResult.invoke_paid",
    "IR.Auto.ServiceRouteModel.execute", "Market.Replay.Stages.routedResult",
    "IR.Auto.ServiceRoutePrice.Certificate.input", "IR.Auto.ServiceRoutePrice.Certificate.output",
    "IR.Auto.ServiceRoutedPrice.certify", "IR.Auto.ServicePeerQuote.Certificate.eval",
    "IR.Auto.ServicePeerQuote.Certificate.blocked", "IR.Auto.ServiceFind.Certificate.checked",
    "IR.Auto.ServiceFind.Certificate.route", "IR.Auto.ServiceFind.Certificate.blocked",
    "IR.Auto.ServicePriceInputs.Certificate.fromAnswer", "IR.Auto.ServicePriceLimits.Certificate.read",
    "Market.Quote.agreement", "Market.Quote.body", "Market.Quote.finishCall", "Market.Quote.returnBound",
    "Market.Quote.startPath", "Market.Quote.beginFrame", "Market.Quote.priceReturn", "Market.Quote.priceBound",
    "Market.Query.checked", "Market.Query.preserved", "Market.Query.blocked", "Market.Peer.Mode.checked",
    "Market.Peer.Quote.checked", "Market.Request.balance", "Market.Request.token", "Market.Request.find",
    "Market.Request.quote", "Market.Request.peer", "Market.Request.payment", "Market.done", "Market.reply",
    "Market.Liquidity.depositOpen", "Market.Liquidity.withdrawOpen", "Market.Liquidity.registry",
    "Market.Liquidity.reserveAdd", "Market.Liquidity.reserveRemove",
    "Exchange.injectLocal", "Exchange.local_iff", "Exchange.localSpec", "Market.localAgreement",
    "Market.localFrame", "Market.localVerified", "Market.decode", "Market.guarded", "Market.rejected",
    "Market.isolation", "Market.dispatch", "Market.unknown", "Market.receive", "Market.Price.run",
    "Market.Query.prepare", "Market.Query.site", "Market.Token.prepared", "Market.Token.checked",
    "Market.Token.returned", "Market.Find.checked", "Market.Send.withdraw", "Market.Send.refund",
    "Market.Send.payment", "World.Execution.Gate.Linear.storage", "World.Execution.Gate.Installed.receipt",
    "World.Execution.Gate.Installed.exception", "World.Execution.StaticRead.Site.checkedWord",
    "World.Execution.PeerCall.Site.checked", "DSL.Exchange.Full.Route.guarded_iff",
    "DSL.Exchange.Full.Liquidity.add_guarded_iff", "DSL.Exchange.Full.Liquidity.remove_guarded_iff",
    "Market.checked", "Market.wired", "Market.installed", "Market.bounded", "Market.fragment",
    "Market.creation", "Market.deploy", "Market.priceInputChecked", "Market.priceOutputChecked",
    "Market.proportionChecked", "IR.GatedBucket.dispatch", "IR.GatedBucket.denied", "IR.GatedService.opened",
    "IR.GatedService.invalid_iff", "IR.GatedService.selected_iff", "World.Execution.eval_storage_at",
    "DSL.Exchange.Full.Route.admits_iff", "Exchange.Route.routed", "Exchange.Price.runTail",
    "Exchange.deploy", "Exchange.creation", "Exchange.selectors", "Exchange.checked", "Exchange.complete",
    "Exchange.decode", "Exchange.malformed", "Exchange.unique", "Exchange.partition", "Exchange.localVerified",
    "Exchange.setup", "Exchange.ledger", "Exchange.Represents.install", "Exchange.Price.run",
    "Exchange.priceInputChecked", "Exchange.priceOutputChecked", "IR.StaticABI.Table.malformed",
    "DSL.Exchange.Full.translated", "DSL.Exchange.Full.valid", "DSL.Exchange.Full.inherited",
    "DSL.Exchange.Full.quote_iff", "DSL.Exchange.Full.abi_shape", "World.Execution.Balance.metered",
    "DSL.CurveLP.view_iff", "DSL.CurveLP.transfer_iff", "DSL.CurveLP.approve_iff",
    "DSL.CurveLP.transferFrom_iff", "DSL.CurveLP.mint_iff", "DSL.CurveLP.burnFrom_iff",
    "DSL.CurveLP.set_minter_iff", "DSL.CurveLP.set_name_iff", "DSL.CurveLP.initializes_iff",
    "DSL.Fixed.index_iff", "DSL.Fixed.signed_index", "DSL.Fixed.canonical_signed",
    "DSL.Fixed.Endpoint.locked", "DSL.Fixed.Endpoint.malformed", "DSL.Fixed.Flow.required",
    "DSL.ThreePool.Tokens.admitted", "DSL.ThreePool.Tokens.Op.preserves",
    "DSL.ThreePool.Tokens.sound", "DSL.ThreePool.Tokens.complete",
    "ThreePool.Math.evalD", "ThreePool.Math.evalY", "Registry.correct", "Registry.getExchange",
    "DSL.ThreePool.valid", "ThreePool.Math.loopPath", "Registry.deployment",
    "DSL.CurveLP.translated", "DSL.CurveLP.valid", "DSL.CurveLP.boot_valid", "DSL.Bounded.Field.holds.unique",
    "LP.lifetime", "LP.history", "LP.runtime", "LP.creation", "LP.deploy", "LP.admits_iff", "DSL.LP.translated",
    "DSL.LP.view_output", "DSL.Contract.admits_included", "DSL.LP.Valid.mint", "DSL.LP.Valid.burn",
    "Proof.Inventory.Constant.compact",
    "LP.complete", "LP.decode", "LP.malformed", "LP.unique",
    "Proof.Inventory.Derived.compact", "LP.Represents.move", "LP.Represents.approve", "LP.creditFits",
    "Proof.Inventory.sized", "Proof.Inventory.Complement.compact", "Proof.Inventory.Split.classify",
    "Proof.Inventory.standard", "Proof.Inventory.certify", "Proof.Inventory.history",
    "Proof.Inventory.Complement.handler", "Proof.Inventory.Complement.installed",
    "DSL.Cell.Committed.fold", "DSL.Cell.Committed.sum", "DSL.Cell.Shape.effect",
    "Stable.Cycle.Volume.checkedLifetime", "Stable.Cycle.Volume.noRoundTrip", "Stable.Cycle.Volume.exactAmounts", "Stable.Cycle.Volume.count",
    "Stable.Cycle.checkedLifetime", "Stable.Cycle.noRoundTrip", "Stable.Cycle.interval",
    "Stable.Cycle.decode_swap", "Stable.Cycle.decode_seed",
    "DSL.Account.meanPrecise", "DSL.Account.reachable", "DSL.Account.reachableMean", "DSL.Account.reachableSum",
    "DSL.Account.Committed.reorder", "DSL.Account.Committed.sum", "DSL.Account.Committed.permuteSum",
    "DSL.Account.Committed.tight", "DSL.Account.Committed.error", "Proof.Account.package",
    "Proof.Account.Refines.strict", "Proof.Account.Linked.history", "Proof.Account.Linked.audit",
    "Proof.Account.Package.history", "Proof.Account.Timeline.committed", "Proof.Account.Timeline.outside",
    "Proof.Account.Package.proofs", "Proof.Account.Audit.sum", "Proof.Account.Audit.error",
    "Proof.Account.Timeline.outputs", "Proof.Account.Audit.meanOutputs", "Proof.Account.certify",
    "Proof.Account.Early.run", "Proof.Account.Early.certify",
    "Proof.Account.Deferred.certify", "Proof.Account.Package.exits", "Proof.Account.dispatch",
    "DSL.Account.Shape.writable", "DSL.Account.Shape.read_iff", "DSL.Account.Shape.transferWrite",
    "DSL.Account.Committed.transport", "DSL.Account.Committed.append",
    "Proof.Account.Migration.intact", "Proof.Account.Migration.linked", "Proof.Account.Migration.reached",
    "Proof.Account.Migration.replay", "Proof.Account.Migration.resume", "Proof.Account.Audit.migrate",
    "Proof.Account.Package.upgrade", "Proof.Account.Package.sameHistories", "Proof.Account.Package.sameReturn",
    "EVM.Create.canonical", "EVM.Create.short",
    "Proof.Account.Proxy.launchAll", "Proof.Account.Proxy.certify",
    "Proof.Account.Proxy.Certified.sound", "Proof.Account.Proxy.Certified.deploy",
    "Proof.Account.Proxy.Ready.audit", "Proof.Account.Proxy.Ready.step",
    "Proof.Account.Proxy.activate_iff", "Proof.Account.Proxy.Receipt.activation",
    "Proof.Account.Proxy.Timeline.active", "Proof.Account.Proxy.Timeline.committed",
    "Proof.Account.Proxy.Timeline.outside", "Proof.Account.Proxy.Effect.changed",
    "Proof.Account.Proxy.creation", "Proof.Account.Proxy.routeOrdinary", "Proof.Account.Proxy.routeAdmin",
    "Proof.Account.Proxy.runCode", "Proof.Account.Proxy.response",
    "Proof.Account.Proxy.reserved", "Proof.Account.Proxy.abi", "Proof.Account.Proxy.full",
    "Proof.Account.Proxy.Config.link", "Proof.Account.Proxy.Config.size",
    "Proof.Account.pair", "Proof.Account.Pair.preserve", "Proof.Account.Pair.streams",
    "Proof.Account.Pair.forward", "Proof.Account.Pair.backward", "Proof.Account.Pair.reverse",
    "Flash.Allowance.execute", "Flash.Allowance.bootstrap", "Flash.Allowance.price",
    "Flash.Allowance.totalBound", "Flash.Allowance.setup",
    "Flash.Allowance.history", "Flash.Allowance.Receipt.summary",
    "Flash.Allowance.replay", "Flash.Allowance.certify",
    "Proof.Account.Linked.replay", "Proof.Account.Package.reachable",
    "Proof.Account.run", "Proof.Account.Deferred.run",
    "Proof.Cell.plainPrecise", "Proof.Cell.bounded", "Proof.Cell.Package.exits",
    "Proof.Cell.Deferred.run", "Proof.Cell.Deferred.certify", "Proof.Cell.Deferred.stored",
    "Flash.Anvil.protectedDeployment", "Flash.LenderGuard.series", "Flash.Client.inactiveAt",
    "Flash.Demo.protectedScenario", "Flash.Demo.Scenario.guarded", "Flash.Isolated.hidden",
    "Flash.protectedHistory", "Flash.repaymentOnly", "Flash.isolatedSeries",
    "Flash.Grant.launch", "Flash.Anvil.deployment", "Flash.Anvil.address",
    "Proof.Cell.Package.funded", "Proof.Cell.Package.smooth", "Proof.Cell.Package.smoothExtremal",
    "DSL.Examples.Smoother.history", "DSL.Examples.Smoother.sharpness", "DSL.Examples.Smoother.monotone",
    "DSL.Examples.Smoother.between", "DSL.Examples.Smoother.stationary", "DSL.Examples.Smoother.precise",
    "Proof.LibraryABI.Certified.method", "Proof.LibraryABI.Certified.closed",
    "Proof.LibraryABI.Certified.installed", "Proof.LibraryABI.Runs.segment",
    "Proof.LibraryABI.fused", "Proof.LibraryABI.slots",
    "Proof.LibraryABI.Branch.key_eq", "Proof.LibraryABI.Branch.firstBill",
    "Proof.LibraryABI.Branch.miss", "Proof.LibraryABI.Branch.checkedBill", "Proof.LibraryABI.Branch.add",
    "DSL.Forward.admits", "EVM.writeRead", "Proof.calldata_words",
    "IR.Auto.tickRight", "IR.Auto.tickLeft", "IR.Auto.tickMask", "IR.Auto.tickMaskRight",
    "Proof.ViewRouter.certify", "Proof.ViewRouter.Delivery.dispatch",
    "Proof.ViewRouter.Versioned.paired", "Proof.ViewRouter.Versioned.history",
    "Proof.ViewRouter.Linked.resolve", "Proof.ViewRouter.Linked.paired",
    "Proof.ViewRouter.Delivery.method", "Proof.ViewRouter.Delivery.conditional",
    "Proof.OracleClient.checked", "Proof.OracleClient.certify", "Proof.OracleClient.unique",
    "Proof.OracleClient.dispatchFor", "Proof.OracleClient.promise", "Proof.OracleClient.exit",
    "Proof.OracleClient.Refines.isolated", "Proof.OracleClient.Refines.returned",
    "Proof.OracleClient.bind", "Proof.OracleClient.Implements.history", "Proof.OracleClient.Bound.program",
    "Proof.OracleClient.linked", "Proof.OracleClient.execute", "Proof.OracleClient.result", "Proof.OracleClient.remote_frame",
    "Proof.LibraryRouter.Linked.package", "Proof.LibraryRouter.Linked.unexposed",
    "Proof.LibraryCall.checked", "Proof.LibraryCall.short", "Proof.LibraryClient.execute",
    "Proof.LibraryClient.pair", "Proof.LibraryClient.Paired.agree",
    "DSL.Property.Binary.prove", "DSL.Property.Binary.Claim.resolve", "Proof.LibraryClient.Delivery.lift",
    "Proof.LibraryClient.Ready.history", "Proof.LibraryClient.report_unchanged",
    "Proof.LibraryClient.Delivery.deploy", "Proof.LibraryClient.Delivery.program",
    "Proof.Binary.substitute", "Proof.Binary.closedABI", "Proof.Inline.encode",
    "Proof.Cell.Package.committed", "Proof.Cell.Refines.committed",
    "Proof.Cell.Package.installed", "Proof.Deployment.Price.created", "DSL.Cell.Committed.arguments",
    "DSL.Examples.CheckedSum.committed",
    "Flash.Demo.scenario", "Flash.Demo.future", "Proof.Cell.Package.strict", "DSL.Cell.meanPrecise", "DSL.Cell.guardedPrecise",
    "DSL.Cell.Mean.History.arguments", "DSL.Cell.Mean.reachable",
    "Proof.Cell.Package.progress", "Proof.Cell.Package.replay", "Proof.Cell.Package.spectrum",
    "Proof.Cell.Exact.rejects", "Proof.Cell.Refines.history", "Proof.Cell.Package.lifetime",
    "Flash.Grant.bootstrap", "Flash.Grant.execute", "Flash.Grant.spec",
    "Proof.Cell.certify", "Proof.Cell.Tight.certify", "Proof.Cell.closed", "Proof.Cell.live",
    "DSL.Examples.Sample.history", "DSL.Examples.Sample.executable",
    "DSL.Examples.Sample.errors", "DSL.Examples.Sample.sharpness",
    "DSL.Examples.CheckedSum.History.exact", "DSL.Examples.CheckedSum.result",
    "Flash.exactHistory", "Flash.physicalHistory", "Flash.Creation.bootstrap", "Flash.Creation.noLoans",
    "Flash.history",
    "Flash.Implements.borrowerEntry", "Flash.Implements.borrowerSuccess", "Flash.Implements.lenderSuccess",
    "Liquidity.HistoryWorld.activity", "Liquidity.HistoryWorld.redeem", "Liquidity.Creation.reconcile",
    "Flash.Client.inactive", "DSL.Examples.Liquidity.Activity.reconcile",
    "DSL.Examples.Liquidity.Activity.protect", "DSL.Examples.Liquidity.Activity.redeem",
    "Flash.implements",
    "Flash.Client.closedABI",
    "Flash.deployment", "Flash.Client.deployment", "Flash.Client.specification", "Flash.View.checked",
    "World.Surface.closed_iff", "World.Surface.Index.iff",
    "Token.closedABI", "V1.closedABI", "Stable.closedABI", "Liquidity.closedABI", "Flash.closedABI",
    "V1.lockedABI", "Stable.lockedABI", "Liquidity.lockedABI",
    "Proof.Guarded.add", "Proof.Guarded.sub", "Proof.Guarded.mul", "Proof.Guarded.div",
    "Proof.InRange.average", "Proof.InRange.sumDiv",
    "Proof.Deployment.add", "Proof.Deployment.sub", "Proof.Deployment.mul", "Proof.Deployment.div",
    "Token.Creation.deployment", "Token.Creation.ready", "Token.certified", "Token.lifetime",
    "Token.checkedHistory", "Token.mismatch_collision",
    "Token.History.reserved", "Token.Fixed.Runtime.preserves",
    "DSL.TokenSource.Compatible.common", "DSL.TokenSource.Compatible.advance",
    "Token.ReturnData.bounded", "Token.ErrorData.bounded",
    "Token.Fixed.bare", "Token.Fixed.Boot.ready",
    "Token.Fixed.Proxy.separate", "Token.Fixed.Proxy.administrative",
    "Token.Fixed.Proxy.Ready.step", "Token.Fixed.Proxy.Step.activation",
    "Token.Fixed.Proxy.Step.changes", "Token.Fixed.Proxy.Ready.audit",
    "Token.Fixed.Proxy.launchAll", "Token.Fixed.Proxy.launchExact",
    "Token.Fixed.Proxy.Checked.lifetime",
    "Token.Fixed.Proxy.Lifetime.checked", "Token.Fixed.Proxy.Lifetime.collision",
    "Token.Fixed.Migration.states", "Token.Fixed.Migration.common", "Token.Fixed.Stored.activate",
    "Token.Fixed.Stored.dispatch", "Token.Fixed.Response.persist",
    "Vault.Asset.outside", "Token.External.Ready.direct",
    "DSL.Examples.Stable.total", "DSL.Examples.Stable.History.progress", "V1.locked",
    "Token.External.standard", "Token.External.certificate", "V1.complete", "V1.checked", "V1.enter", "V1.rejected",
    "V1.certified", "V1.Creation.bootstrap", "V1.Job.allGas", "V1.Job.sufficient",
    "V1.Order.live", "V1.Order.Paid.children", "V1.Job.afterCalls",
    *upgrade.ROOTS,
    "Stable.certified", "Stable.Trade.certified", "Stable.Seed.certified",
    "Stable.Trade.resolve", "Stable.Seed.resolve", "Stable.Trade.settle",
    "DSL.Examples.V1.progress", "V1.noDilution", "Stable.noDilution", "Stable.surplusHistory",
    "Stable.binding", "V1.binding", "Stable.Creation.checkedLifetime", "V1.Creation.checkedLifetime",
    "Stable.history", "Stable.Creation.lifetime",
    "V1.history", "V1.Creation.lifetime",
    "Stable.Trade.Receipt.exactLogs", "Stable.Seed.Receipt.exactLogs",
    "Stable.rejected", "Stable.unambiguous", "Stable.complete", "Stable.View.certified",
    "Stable.Seed.prepare", "Stable.Seed.denied", "Stable.Seed.readonly", "Stable.beginPrice",
    "Stable.Transfer.Valid.checkedCall", "Stable.Loop.solve",
    "Stable.enter", "Stable.deployment", "V1.Order.liveBound",
    "Stable.Creation.bootstrap", "Stable.Trade.entered", "Stable.SwapCommit.exec",
    "Stable.price", "Stable.Custody.exchange", "Stable.Custody.seed",
    "Stable.Batch.seed", "Stable.Batch.swap", "Stable.Setup.load", "Stable.large_input", "EVM.Wide.product", "Token.MaxGas.transferFrom",
    "V1.unambiguous", "V1.deployment", "V1.representation",
    "V1.View.certified", "V1.Quote.price", "V1.Quote.rejected", "V1.Quote.swap_iff",
    "V1.Quote.buy_iff", "V1.Site.executed", "V1.Custody.call",
    "V1.Seed.prepare", "V1.Seed.denied", "V1.Seed.readonly", "V1.Seed.success_iff",
    "V1.Commit.seedExec", "V1.Commit.tradeExec", "V1.Site.checkedCall", "V1.StorageRep.call",
    "DSL.Examples.StableMath.no_dilution", "DSL.Examples.Stable.swap_success_iff",
    "DSL.Examples.Stable.Priced.level", "DSL.Examples.Stable.Priced.extrema",
    "DSL.Examples.Token.total", "DSL.Examples.Token.Reachable.positive_allowance",
    "Token.Creation.attached", "Token.Creation.cell", "Token.Creation.complete",
    "Token.binding", "Token.complete", "Token.unambiguous", "Token.decoded",
    "Token.malformed", "Token.Metadata.certified", "Token.balanceOfCertified", "Token.allowanceCertified",
    "DSL.Examples.V1.total", "DSL.Examples.V1.deploy_iff", "DSL.Examples.V1.seed_iff", "DSL.Examples.V1.swap_iff",
    "DSL.Examples.V1.buy_iff", "DSL.Examples.V1.swap_success_iff", "DSL.Examples.V1.buy_success_iff", "World.Examples.Quota.migrate", "World.Examples.Quota.switchStorage",
    "Liquidity.HistoryWorld.preserves", "Liquidity.HistoryWorld.certifiedHistory", "Liquidity.HistoryWorld.surplus",
    "Liquidity.Creation.rate", "Liquidity.Creation.live_iff", "Liquidity.Creation.growth",
    "Liquidity.Creation.boundary", "Liquidity.Creation.donations", "Liquidity.Creation.attribution",
    "DSL.Examples.Liquidity.Activity.report", "DSL.Examples.Liquidity.Activity.continuous_iff",
    "DSL.Examples.Liquidity.Activity.attribution", "DSL.Examples.Liquidity.Activity.columns",
    "Liquidity.Creation.checkedLifetime", "Liquidity.Creation.preflight_sound",
    "Liquidity.Creation.independent", "Liquidity.Creation.explained",
    "Liquidity.certified", "Liquidity.Job.allGas", "Liquidity.Job.sufficient", "Liquidity.Job.afterCalls",
    "Liquidity.Job.route", "Liquidity.Job.frame",
    "Liquidity.Job.denied", "Liquidity.Job.readonly", "Liquidity.Job.runStatic", "Liquidity.Job.runDenied",
    "Liquidity.Change.prepare", "Liquidity.HistoryWorld.preservesOf", "Liquidity.HistoryWorld.refines",
    "Liquidity.HistoryWorld.surplusOf", "Liquidity.HistoryWorld.independentOf",
    "Flash.Loan.queryLive", "Flash.Loan.sendLive", "Flash.Loan.resolveLive",
    "Flash.Client.Solvent.payments", "Flash.Repay.live", "Flash.Outbound.live",
    "Flash.Client.live", "Flash.Client.fundLive", "Flash.Client.Complete.solvent", "Flash.Client.rejected",
    "Flash.Client.progress", "Flash.Client.success_iff",
    "Liquidity.deployment", "Liquidity.complete", "Liquidity.unambiguous", "Liquidity.enter",
    "Liquidity.rejected", "Liquidity.locked", "Liquidity.separate", "Liquidity.Represents.moved",
    "Liquidity.Represents.issue", "Liquidity.View.reads", "Flash.Client.Ready.returned",
    "DSL.Examples.Liquidity.Rates.claims", "DSL.Examples.Liquidity.shares_bound",
    "Liquidity.LP.correct", "Liquidity.LP.progress", "Liquidity.Seed.prepare", "Liquidity.Seed.rejected",
    "Liquidity.History.preserves", "Liquidity.noninterference", "Liquidity.holder_protected",
    "Liquidity.Site.checkedCall", "Liquidity.Order.settlement", "Liquidity.Order.liveBound",
    "Liquidity.Order.Paid.children", "Liquidity.Order.Paid.unchanged", "Liquidity.Custody.call",
    "Liquidity.Commit.seedExec", "Liquidity.Commit.provideExec", "Liquidity.Commit.removeExec",
    "Liquidity.Commit.tradeExec", "Liquidity.Commit.seedLive", "Liquidity.Commit.provideLive",
    "Liquidity.Commit.removeLive", "Liquidity.Commit.tradeLive",
    "Liquidity.Commit.Operation.resolve", "Liquidity.Commit.Operation.execute", "Liquidity.Commit.Operation.events",
    "Liquidity.Job.trade_matches", "Liquidity.Job.Matches.specification", "Liquidity.Creation.bootstrap",
    "Liquidity.Creation.created_iff", "Liquidity.Linked.visitA", "Liquidity.Linked.visitB",
    "Liquidity.Custody.available_iff", "Liquidity.Custody.fullExit", "Liquidity.Custody.redeem",
    "Liquidity.Job.enabled", "Liquidity.Job.agrees", "Liquidity.Job.specification",
    "Liquidity.Job.paid.effects", "Liquidity.Job.available", "Liquidity.Job.children.custody",
    "Liquidity.Commit.Operation.Receipt.linked", "Liquidity.Commit.Operation.Receipt.unchanged",
    "Liquidity.View.certified", "Liquidity.Quote.price", "Liquidity.Quote.rejected",
    "Flash.Client.certified", "DSL.Examples.Liquidity.Epoch.preserves",
    "Flash.Client.verified", "Flash.Client.checked", "Flash.Client.Returned.delta", "Flash.Client.net",
    "DSL.Examples.Liquidity.total", "DSL.Examples.Liquidity.success_iff", "DSL.Examples.Liquidity.step_properties",
    "Flash.complete", "Flash.binding", "Flash.unique", "Flash.active_iff",
    "Flash.enter", "Flash.rejected", "Flash.lockedBeforeEffects", "Flash.duringFlash",
    "Flash.noRead", "Flash.noDirectRepay", "Flash.denyAll",
    "Flash.Repay.packet", "Flash.Repay.collect", "Flash.Site.inspect", "Flash.revertEmpty",
    "Flash.Repay.checked", "Flash.Outbound.begin", "Flash.Block.solvent", "Flash.Block.underpaid",
    "Flash.Loan.expose", "Flash.Loan.exposed", "Flash.Loan.closeGate", "Flash.Loan.sealedAgain",
    "Flash.Loan.checked", "World.Execution.metered", "World.Execution.readOnly",
    "Flash.Loan.execute", "Flash.Loan.query", "Flash.Loan.disburse",
    "Proof.Inline.move", "Proof.Inline.tick", "Flash.Loan.fund",
    "Flash.Loan.specification", "Flash.Loan.commit", "Flash.Loan.overflow",
    "Flash.Loan.paid", "Flash.Loan.underpaid", "Proof.Binary.linked",
    "Flash.Outbound.executed", "Token.External.Profile.entered", "Token.External.Visit.profile",
    "Token.External.Summary.success", "V1.Site.Enabled.budgetAt", "Stable.Creation.checkedWith",
    "World.Examples.Flash.guarded", "World.Examples.ExternalAdd.inline_block",
    "World.Examples.ExternalAdd.receipt", "World.Examples.ExternalAdd.linked",
]
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def run(*args, **kwargs):
    print("+", *args, flush=True)
    return subprocess.run(args, check=True, text=True, **kwargs)


def literal(path):
    return str(list(bytes.fromhex(path.read_text().strip().removeprefix("0x"))))


def audit(tmp):
    src = tmp / "Audit.lean"
    lines = ["import Hence", "open Hence",
             "set_option maxRecDepth 16000"]
    lines.append(upgrade.audit())
    lines.append("example : IR.Auto.Batch.Isolation ThreePool.init ThreePool.code "
                 "(DSL.ThreePool.methods.map (fun d => d.header)) := "
                 "IR.Auto.Batch.Timed.Lifetime.isolation ThreePool.lifetime")
    for theorem, cert in [("Complete", "complete"), ("Dispatch", "dispatch")]:
        lines.append(f"example : IR.Auto.Coverage.{theorem} ThreePool.code ThreePool.plan ThreePool.storage "
                     f"DSL.ThreePool.Events.all DSL.ThreePool.methods ThreePool.groups := ThreePool.{cert}")
    lines.append("example : IR.Auto.Surface.Views ThreePool.code ThreePool.plan ThreePool.fields "
                 "(IR.Auto.FrameProof.pick DSL.ThreePool.methods ThreePool.readRows) := ThreePool.publicReads")
    lines.append("example : (IR.Auto.FrameProof.pick DSL.ThreePool.methods ThreePool.admin).length = ThreePool.admin.length ∧ "
                 "∀ d ∈ IR.Auto.FrameProof.pick DSL.ThreePool.methods ThreePool.admin, "
                 "IR.Auto.FrameProof.Linked ThreePool.code ThreePool.plan ThreePool.storage d := ThreePool.localWrites")
    for claim, proof in (("eventSet", "applyEvents"), ("proposalSet", "proposalEvents"),
                         ("ampQuery", "amplification"), ("ampAction", "freeze"), ("ampChange", "schedule"),
                         ("remoteSet", "remotes"), ("quotes", "prices"),
                         ("sequenceSet", "sequences"), ("virtualSet", "virtual"),
                         ("removeSet", "removal"), ("estimateSet", "estimated"),
                         ("depositSet", "deposited"), ("tradeSet", "swapped"), ("singleSet", "singleViewed"),
                         ("singleWriteSet", "singleRemoved"), ("imbalanceSet", "unbalanced")):
        lines.append(f"example : ThreePool.{claim} ThreePool.code ThreePool.plan := ThreePool.{proof}")
    for ns, source in (("CurveLP","CurveLP"), ("LP","LiquidityToken"), ("Exchange","Exchange"), ("Exchange.Full","ExchangeActions")):
        data = list((ROOT / f"examples/historical/{source}.hence").read_bytes())
        lines.append(f"set_option maxHeartbeats 16000000 in set_option maxRecDepth 96000 in example : DSL.{ns}.raw = {data} := by rfl")
    for op, (selector, init_cost, yes, no) in OPS.items():
        key = op.lower()
        init = literal(WORK / f"{key}.creation.hex")
        rt = literal(WORK / f"{key}.runtime.hex")
        lines.append(f'example : Proof.Binary Examples.{op} "{key}" 0x{selector} {init} {rt} '
                     f'{init_cost} {yes} {no} Certificates.{op}.method := Certificates.{op}.certified')
    for name, kind in [("code","runtime"), ("init","creation")]:
        exchange = literal(ROOT / f"backend/lp.{kind}.hex")
        lines.append(f"example : LP.{name} = {exchange} := by decide +kernel")
        part = literal(ROOT / f"backend/exchange.{kind}.hex")
        lines.append(f"example : Exchange.{name} = {part} := by decide +kernel")
        part = literal(ROOT / f"backend/market.{kind}.hex")
        lines.append(f"set_option maxRecDepth 64000 in example : Market.{name} = {part} := by decide +kernel")
        bs = literal(ROOT / f"backend/token.{kind}.hex")
        lines.append(f"example : Token.{name} = {bs} := by decide +kernel")
        flash = literal(ROOT / f"backend/flash.{kind}.hex")
        lines.append(f"example : Flash.{name} = {flash} := by decide +kernel")
        client = literal(ROOT / f"backend/flash_client.{kind}.hex")
        lines.append(f"example : Flash.Client.{name} = {client} := by decide +kernel")
        grant = literal(WORK / f"flash_grant.{kind}.hex")
        definition = "Flash.Grant.init" if kind == "creation" else "Flash.Client.code"
        lines.append(f"example : {definition} = {grant} := by decide +kernel")
        lp = literal(ROOT / f"backend/liquidity.{kind}.hex")
        lines.append(f"example : Liquidity.{name} = {lp} := by decide +kernel")
        pool = literal(ROOT / f"backend/v1.{kind}.hex")
        lines.append(f"example : V1.{name} = {pool} := by decide +kernel")
        stable = literal(ROOT / f"backend/stable.{kind}.hex")
        lines.append(f"example : Stable.{name} = {stable} := by decide +kernel")
    client = literal(ROOT / "backend/flash_client.runtime.hex")
    lines.append(f"example : World.Surface.Closed DSL.Examples.FlashClient {client} := Flash.Client.closedABI")
    lender = literal(ROOT / "backend/flash.runtime.hex")
    boot = literal(ROOT / "backend/flash.creation.hex")
    borrower_boot = literal(ROOT / "backend/flash_client.creation.hex")
    lines.append(f"example : Flash.Implements {boot} {lender} {borrower_boot} {client} := Flash.implements")
    for ns, spec, file, fees in [("Flash", "Flash", "flash", "60562 151683"),
                                ("Flash.Client", "FlashClient", "flash_client", "55186 79641")]:
        init = literal(ROOT / f"backend/{file}.creation.hex")
        rt = literal(ROOT / f"backend/{file}.runtime.hex")
        lines.append(f"example : Proof.Deployment.Price DSL.Examples.{spec} {init} {rt} {fees} := {ns}.deployment")
    for profile in ("Token", "V1", "Stable", "Liquidity", "Flash"):
        rt = literal(ROOT / f"backend/{profile.lower()}.runtime.hex")
        lines.append(f"example : World.Surface.Closed DSL.Examples.{profile} {rt} := {profile}.closedABI")
        if profile in ("V1", "Stable", "Liquidity"):
            lines.append(f"example : World.Surface.Locked {rt} := {profile}.lockedABI")
        if profile != "Flash":
            lines.append(f"example : {profile}.Implements {rt} := {profile}.certified")
    for name in ROOTS:
        lines.append(f"#print axioms Hence.{name}")
    src.write_text("\n".join(lines) + "\n")
    proc = subprocess.run(["lake", "env", "lean", src], text=True, capture_output=True)
    print(proc.stdout, proc.stderr, sep="")
    proc.check_returncode()
    check_axioms(proc.stdout, ROOTS)


def check_axioms(output, names):
    for name in names:
        pattern = rf"^'Hence\.{re.escape(name)}' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])$"
        rows = re.findall(pattern, output, flags=re.MULTILINE)
        if len(rows) != 1:
            raise SystemExit(f"Expected one axiom report for {name}, found {len(rows)}")
        used = {a.strip() for a in rows[0].split(",")} if rows[0] else set()
        extra = used - ALLOWED
        if extra:
            raise SystemExit(f"Unexpected axioms for {name}: {sorted(extra)}")


def lean_workers():
    from fixed_views import workers
    if os.environ.get("LEAN_NUM_THREADS") == "1":
        return 1
    return min(2, workers(), int(replay_threads()))


def lean_suite(calls):
    """Run independent inputs with fresh Lean processes and ordered diagnostics."""
    env = lake_build.lean_environment(ROOT)

    def check(args):
        return lake_build.read(["lean", *args], cwd=ROOT, env=env, text=True,
                               stdout=subprocess.PIPE, stderr=subprocess.STDOUT)

    with ThreadPoolExecutor(max_workers=lean_workers()) as pool:
        jobs = [pool.submit(check, args) for args in calls]
        try:
            for job in jobs:
                proc = job.result()
                print("+ lake env", *proc.args, flush=True)
                print(proc.stdout, end="", flush=True)
                proc.check_returncode()
        finally:
            for job in jobs:
                job.cancel()


# Always checked, either in compiler_regressions --linked or in the protocol suite.
LINKED_PROBES = ("FixedPost", "FixedPostExpr", "FixedSends", "RoleEffects", "ReadEstimates", "LeafRead", "MoveGas", "LiquidityGas", "FlowGas", "QueryGas", "Stitch")


def protocol_probes(bundle):
    # Row inference has a dedicated suite below in both modes.
    return (
        "Underflow", "Network", "LiveInputs", "CodeDirect", "CodeProbe", "CodeReceipts", "ServiceTotal", "ServiceJournal", "LocalImages", "InferRows", "PoolABI", "Coverage", "Bounds", "Constructor",
        "LocalCreate", "LocalCreateStorage", "AtomicFactory", "AtomicFactorySource", "CreateBoot",
        "ReadWord", "WriteWord", "GuardSlot", "CopyInit", "CheckCreated", "CreateRefusal", "SetupPayload", "EmptyReply",
        "ClientBudget", "ProjectAdmission", "LocalSelector", "UpdateFilters",
        "Lifetime", "Progress", "RemoteBudget", "SequenceBudget", "ExternalTotal", "TokenReceipts",
        "LocalMethods", "Roles", "AddressArguments", "LPExternal", "Projection", "Preservation",
        "ServiceQuery", "ServiceReserve", "ServiceCharge", "ServiceTradeDecision",
    ) + (() if bundle else LINKED_PROBES)


def inference_suite():
    names = ("InferReadRows", "InferLocalRows", "InferKernelRows", "InferSeriesRows",
             "InferQueryRows", "InferUintAction", "LocatePair", "LocatePayout")
    lean_suite(("--trust=0", ROOT / "scripts" / f"Test{name}.lean") for name in names)


def mutation(tmp):
    env = lake_build.lean_environment(ROOT)

    def changed_model(case):
        name, before, after = case
        model = ROOT / f"Hence/DSL/Examples/{name}.lean"
        spec = ROOT / f"examples/cells/{name}.hence"
        path = tmp / f"{name}.lean"
        path.write_text(model.read_text().replace(f"../../../examples/cells/{name}.hence", spec.name))
        source = spec.read_text()
        (tmp / spec.name).write_text(source)
        print("+ lake env lean", path, flush=True)
        lake_build.read(["lean", path], cwd=ROOT, env=env, check=True)
        if source.count(before) != 1:
            raise SystemExit(f"Stale {name} mutation")
        (tmp / spec.name).write_text(source.replace(before, after))
        test = lake_build.read(["lean", path], cwd=ROOT, env=env, text=True, capture_output=True)
        if test.returncode == 0 or "decide" not in test.stdout or "false" not in test.stdout:
            raise SystemExit(f"Unexpected {name} mutation result: {test.stdout} {test.stderr}")
        print(f"{name} rejects a changed arithmetic specification", flush=True)

    # Each pair has private .lean and .hence files. Require the unmodified
    # specification to pass before changing the file at the same path.
    cases = [("Sample", "/ 2", "/ 3"), ("CheckedSum", "256 - 1", "256 - 2")]
    with ThreadPoolExecutor(max_workers=lean_workers()) as pool:
        list(pool.map(changed_model, cases))
    # Keep the original path theorem but change the ADD opcode to STOP.
    # Remove the compiler-equality test so it cannot mask a vacuous path proof.
    lines = (ROOT / "Hence/Certificates/Add.lean").read_text().splitlines()
    index = next(j for j, line in enumerate(lines) if line.startswith("def rt :"))
    prefix = lines[index].split("[")[0]
    data = list(bytes.fromhex((WORK / "add.runtime.hex").read_text().strip().removeprefix("0x")))
    if data[7] != 1:
        raise SystemExit("Update the mutation fixture for the new ADD offset")
    data[7] = 0
    lines[index] = prefix + str(data)
    lines = [line for line in lines if not line.startswith("theorem emitted ")]
    cut = next(j for j, line in enumerate(lines) if line.startswith("theorem branch "))
    mutated = tmp / "Mutation.lean"
    mutated.write_text("\n".join(lines[:cut] + ["end Hence.Certificates.Add"]) + "\n")
    test = lake_build.read(["lean", mutated], cwd=ROOT, env=env, text=True, capture_output=True)
    if test.returncode == 0 or "Tactic `rfl` failed" not in test.stdout or "pc := 7" not in test.stdout:
        raise SystemExit(f"Unexpected mutation result: {test.stdout}\n{test.stderr}")
    print("ADD → STOP rejected by the instruction proof at pc=7", flush=True)


def replay_threads():
    value = os.environ.get("HENCE_REPLAY_THREADS")
    if value is not None:
        if not value.isdecimal() or not 0 < int(value) <= 64:
            raise SystemExit("Expected HENCE_REPLAY_THREADS in [1, 64]")
        return value
    try:
        available = int(Path("/proc/meminfo").read_text().split("MemAvailable:")[1].split()[0])
        if available >= 32 * 1024**2 and len(os.sched_getaffinity(0)) >= 4:
            return "4"
    except (AttributeError, OSError, ValueError, IndexError):
        pass
    return "2"


def stamp(path):
    stat = path.stat()
    return stat.st_dev, stat.st_ino, stat.st_ctime_ns, hashlib.sha256(path.read_bytes()).digest()


def build_inputs(sources):
    """Fail closed if a source or an include_str input changes during a frozen run."""
    config = ROOT / "lakefile.toml"
    inputs = [ROOT / spec["path"] for spec in tomllib.loads(config.read_text()).get("input_file", [])]
    return {p: stamp(p) for p in [config, ROOT / "lake-manifest.json", ROOT / "lean-toolchain",
                                  *sources, *inputs]}


def freeze(snapshot, sources):
    """Bind the build used by the audit to the independent replay, including sidecars."""
    marks = {}
    for src in sources:
        rel = src.relative_to(ROOT).with_suffix(".olean")
        (snapshot / rel.parent).mkdir(parents=True, exist_ok=True)
        for suffix in ("", ".server", ".private"):
            part = rel.with_name(rel.name + suffix)
            before, copy = LIB / part, snapshot / part
            if suffix and not before.exists():
                marks[before] = marks[copy] = None
                continue
            marks[before] = stamp(before)
            shutil.copyfile(before, copy)
            marks[copy] = stamp(copy)
            if marks[before][-1] != marks[copy][-1]:
                raise SystemExit(f"Inconsistent replay copy of {part}")
    return marks


def unchanged(marks):
    for path, mark in marks.items():
        if (stamp(path) if path.exists() else None) != mark:
            raise SystemExit(f"Module changed during checks: {path}")


@contextmanager
def replay(tmp, sources):
    # Isolate replay from old build outputs. Start as soon as the fresh build
    # finishes, while audit and generated packages use those same modules.
    snapshot = tmp / "replay"
    marks = freeze(snapshot, sources)
    wanted = {".".join(src.relative_to(ROOT).with_suffix("").parts) for src in sources}
    prefix = subprocess.check_output(["lean", "--print-prefix"], text=True).strip()
    env = {**os.environ, "LEAN_PATH": str(snapshot), "LEAN_NUM_THREADS": replay_threads()}
    print(f"Starting leanchecker for {len(wanted)} modules on {env['LEAN_NUM_THREADS']} threads", flush=True)
    # Direct to disk so output can never fill a pipe while checks are in progress.
    with (tmp / "replay.log").open("w+") as log, subprocess.Popen(
            [Path(prefix) / "bin/leanchecker", "-v", "Hence"], text=True,
            env=env, cwd=snapshot, stdout=log, stderr=subprocess.STDOUT) as proc:
        try:
            yield
            code = proc.wait()
        except BaseException:
            proc.kill()
            raise
        log.seek(0)
        output = log.read()
    if code:
        raise SystemExit(f"leanchecker exited with {code}\n{output}")
    seen = re.findall(r"^replaying (\S+)$", output, flags=re.MULTILINE)
    if sorted(seen) != sorted(wanted):
        raise SystemExit(f"Unexpected replay coverage: missing {wanted - set(seen)}, extra {set(seen) - wanted}")
    unchanged(marks)


def check_imports(sources):
    # A stray olean from a previous build can otherwise enter replay.
    paths = {".".join(p.relative_to(ROOT).with_suffix("").parts): p for p in sources}
    pending, seen = ["Hence"], set()
    while pending:
        name = pending.pop()
        if name in seen:
            continue
        seen.add(name)
        for dep in re.findall(r"^\s*(?:public\s+)?import\s+(Hence[.\w]*)", paths[name].read_text(), re.M):
            if name.startswith("Hence.DSL.") and not (dep == "Hence.DSL" or dep.startswith("Hence.DSL.")):
                raise SystemExit(f"Specification imports a backend: {name} -> {dep}")
            pending.append(dep)
    # scripts/test_core_library.py builds each module of the Core engine and checks its axioms.
    if missing := sorted(name for name in paths.keys() - seen if not name.startswith("Hence.Core.")):
        raise SystemExit(f"Not imported by Hence.lean: {missing}")


def cell_suite():
    import account_upgrade
    import check_cells
    check_cells.suite()
    account_upgrade.suite()
    run(sys.executable, "bench/report_cell.py", "--offline")
    run(sys.executable, "bench/deferred.py", "--offline")
    run(sys.executable, "bench/accounts.py", "--offline", "--require-win")


def formula_suite(tmp):
    from formula import checked

    def one(example):
        with TemporaryDirectory(dir=tmp) as folder:
            package = checked(example.read_bytes().decode("utf-8"), Path(folder))
        if example.parent == ROOT / "examples":
            out = WORK / example.stem
            out.mkdir(exist_ok=True)
            for name, data in package.items():
                (out / name).write_text(data)

    sources = sorted((ROOT / "examples").glob("*.hence")) + sorted((ROOT / "tests/formula").glob("*.hence"))
    with ThreadPoolExecutor(max_workers=3) as workers:
        list(workers.map(one, sources))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bundle", action="store_true", help="include the asset bundle, LP history, and stateful compiler examples")
    args = parser.parse_args()
    os.chdir(ROOT)
    WORK.mkdir(exist_ok=True)
    run(sys.executable, "-B", "scripts/test_audit_output.py")
    sources = [ROOT / "Hence.lean", *sorted((ROOT / "Hence").rglob("*.lean"))]
    inputs = build_inputs(sources)
    check_imports(sources)
    check_batch_imports.check()
    run("lake", "build")
    run(sys.executable, "-B", "scripts/check_evm_closure.py")
    run(sys.executable, "-B", "scripts/test_code_coverage.py")
    run(sys.executable, "-B", "scripts/test_mcopy.py")
    run(sys.executable, "-B", "scripts/test_bundle.py")
    with TemporaryDirectory(dir=WORK) as folder, replay(Path(folder), sources):
        checks(args)
    unchanged(inputs)
    print(f"Replayed {len(sources)} local modules", flush=True)


MARKET_TESTS = (
    "imports", "entry", "replay", "history", "liquidity_execution", "surface", "segments", "pc",
    "trade", "word_bounds", "interaction_failures", "reserve", "trades", "price_inputs", "price_limits",
    "quote_result", "quote_gas", "swap_gas", "peer_gas", "settlement", "payout", "pay_eth", "direct_eth",
    "peer_quote", "static_gas", "peer_payment", "completion", "receipt", "peer_completion",
    "proportion", "lp_limits", "liquidity_entry", "liquidity_gas", "liquidity_frame", "refusal_gas", "liquidity_logs", "liquidity_pay", "route_settlement",
    "routed_price", "find", "seed", "first_issue", "more_issue", "redemption",
    "trade_entry", "routes", "route_guard", "route_budget", "impact", "requests", "wire_table", "route_timing", "route_gas", "route_resolution", "views", "boundaries",
    "token_composition", "floor", "route_orders", "input_limit", "sale_limit",
)
MARKET_BUNDLE_TESTS = ("fee", "denial", "model", "recompile", "access", "factory_history", "next_probe")  # Includes tests using the pinned Anvil.


def market_cases(bundle):
    return MARKET_TESTS + (MARKET_BUNDLE_TESTS if bundle else ())


AUTO_TESTS = (
    ("auto", "--full"),
    ("auto_routing",),
    ("auto_entry",),
    ("auto_extension",),
    ("atomic_tail",),
    ("auto_gas",),
    ("auto_leaf",),
    ("auto_instruction",),
    ("auto_constructor_gas",),
    ("auto_denials",),
    ("affine_ranges", "--linked"),
    ("auto_curves", "--linked", "--history"),
    ("auto_local", "--linked"),
    ("auto_quotes", "--linked"),
    ("auto_arguments",),
    ("auto_entity",),
    ("auto_issuance",),
    ("auto_bank_constructor",),
    ("auto_transfer",),
    ("auto_field_inference",),
    ("auto_totals",),
    ("auto_bank_upgrade", "--linked"),
    ("auto_recode", "--linked"),
    ("auto_retention",),
    ("auto_word", "--linked"),
    ("auto_packing", "--linked"),
    ("auto_select", "--linked"),
    ("auto_grouped", "--linked"),
    ("auto_workload", "--linked"),
    ("auto_quotient", "--linked"),
    ("auto_product", "--linked"),
    ("auto_muldiv", "--linked"),
    ("auto_fees", "--linked"),
)


def parallel_tests(commands, count):
    """Use a fresh interpreter per case. Report failures without waiting for earlier tests."""
    with ThreadPoolExecutor(max_workers=count) as pool:
        jobs = {pool.submit(run, sys.executable, "-B", *cmd, cwd=ROOT): cmd
                for cmd in commands}
        failure = None
        for job in as_completed(jobs):
            if job.cancelled():
                continue
            try:
                job.result()
            except Exception as error:
                print("Failed", *jobs[job], error, file=sys.stderr, flush=True)
                if failure is None:
                    failure = error
                    for other in jobs:
                        other.cancel()
        if failure is not None:
            raise failure


def market_suite(cases=MARKET_TESTS):
    """Run long checks first. Test workers only consume the already frozen build."""
    from fixed_views import workers
    count = min(int(replay_threads()), workers())
    if os.environ.get("LEAN_NUM_THREADS") == "1":
        count = 1

    parallel_tests((("scripts/check_market.py", name) for name in cases), count)


def auto_suite(cases=AUTO_TESTS):
    parallel_tests((("scripts/test_auto_suite.py", *case) for case in cases), lean_workers())


# Only independent, read-only controls. CLI and rebuild tests keep their own
# normal Lake builds and exercise changes to the dependency graph.
FIXED_TESTS = (
    "conformance", "series", "payouts", "calls", "kernel", "queries", "mixed_queries",
    "choice_queries", "indexed_pair", "indexed_payout", "product_plan",
    "liquidity", "payout", "exchange", "imbalance", "deposit",
)


# The linked compiler suite schedules these after preparing its imports.
# Start the longest Anvil/Lean histories first.
FIXED_TYPED_TESTS = (
    "send_error_links", "errors", "move_guards", "send_errors", "indexed_errors", "error_bounds",
)


def fixed_suite(cases=FIXED_TESTS):
    parallel_tests((("scripts/check_fixed.py", name) for name in cases), lean_workers())


def checks(args):
    run("lake", "env", "lean", "--run", "scripts/Emit.lean")
    run(sys.executable, "scripts/prove.py", "--check")
    run(sys.executable, "backend/generate.py")
    run(sys.executable, "backend/lp.py", "--check")
    run(sys.executable, "backend/exchange.py", "--check")
    run(sys.executable, "backend/market.py", "--check")
    market_suite(market_cases(args.bundle))
    if args.bundle:
        auto_suite()
        run(sys.executable, "-B", "scripts/test_fixed_calculations.py")
        run(sys.executable, "-B", "scripts/test_fixed_ramp_gas.py")
    run(sys.executable, "backend/bucket.py", "--check")
    run(sys.executable, "-B", "backend/three_pool.py", "--check")
    protocol_args = ["--round-trip", "market-slices"] if args.bundle else []
    run(sys.executable, "-B", "scripts/test_hence_protocol.py", *protocol_args)
    run(sys.executable, "-B", "scripts/test_example_market_token.py")
    run(sys.executable, "-B", "scripts/test_hence_market.py", "--explain-only")
    run(sys.executable, "-B", "scripts/test_lift.py")
    run(sys.executable, "-B", "scripts/test_lift_kernel.py")
    run(sys.executable, "-B", "scripts/test_lift_chain.py")
    run(sys.executable, "-B", "scripts/test_lift_graph.py")
    run(sys.executable, "-B", "scripts/test_fixed_catalogue.py")
    run(sys.executable, "-B", "scripts/test_fixed_pool_names.py")
    run(sys.executable, "-B", "scripts/test_shared_layout.py")
    run(sys.executable, "-B", "scripts/test_shared_exits.py")
    run(sys.executable, "-B", "scripts/test_shared_actions.py")
    if not args.bundle:  # compiler_regressions --linked runs the same check in bundles
        run(sys.executable, "-B", "scripts/test_fixed_batch.py", "--linked")
    run(sys.executable, "-B", "scripts/test_fixed_getters.py")
    run(sys.executable, "-B", "scripts/test_fixed_constructor.py")
    run(sys.executable, "-B", "scripts/test_fixed_updates.py")
    fixed_suite()
    run(sys.executable, "-B", "scripts/test_fixed_shared.py", "--linked")
    run(sys.executable, "-B", "scripts/test_fixed_mixed_calls.py")
    run(sys.executable, "-B", "scripts/test_fixed_rounding.py")
    run(sys.executable, "-B", "scripts/test_fixed_event_bounds.py")
    # Start the long LocalImages pass alongside the shorter controls.
    lean_suite(("--trust=0", f"scripts/Test{name}.lean") for name in protocol_probes(args.bundle))
    run(sys.executable, "-B", "scripts/compiler_regressions.py", *(["--linked"] if args.bundle else []))
    if args.bundle and os.environ.get("FIXED_ANVIL") == "1":
        run(sys.executable, "-B", "scripts/check_atomic_factory.py")
    run(sys.executable, "-B", "scripts/test_lift_ack.py")
    run(sys.executable, "-B", "scripts/test_lift_remote.py")
    run(sys.executable, "-B", "scripts/test_lift_sequence.py")
    run(sys.executable, "-B", "scripts/test_account_gate.py")
    run(sys.executable, "backend/v1.py")
    run(sys.executable, "backend/liquidity.py")
    run(sys.executable, "backend/flash_client.py")
    run(sys.executable, "backend/stable.py")
    run(sys.executable, "backend/flash.py")
    run(sys.executable, "scripts/test_fixed.py", "--sources")
    run(sys.executable, "scripts/test_release.py")
    run(sys.executable, "-B", "scripts/test_auto_trust.py")
    run(sys.executable, "scripts/test_liquidity_trace.py")
    upgrade.check()
    run(sys.executable, "scripts/router.py", "--check")
    run(sys.executable, "scripts/pool.py", "--check")
    run(sys.executable, "scripts/token_dispatch.py", "--check")
    run(sys.executable, "scripts/segments.py", "--check")
    segments = {
        "scripts/liquidity_seed": "Liquidity/SeedPaths", "scripts/liquidity_commit": "Liquidity/CommitPaths",
        "scripts/liquidity_change": "Liquidity/ChangePaths",
        "scripts/liquidity_transfer": "Liquidity/TransferPaths",
        "scripts/liquidity_views": "Liquidity/ViewPaths", "scripts/flash_client": "Flash/ClientPaths",
        "scripts/flash_entry": "Flash/EntryPaths",
        "scripts/flash_calls": "Flash/CallPaths",
        "scripts/flash_loan": "Flash/LoanPaths",
        "scripts/v1_views": "V1/ViewPaths", "scripts/v1_commit": "V1/CommitPaths",
        "backend/v1-seed": "V1/SeedPaths", "scripts/stable_views": "Stable/ViewPaths",
        "scripts/stable_setup": "Stable/SetupPaths",
        "scripts/stable_seed_commit": "Stable/SeedCommitPaths",
        "scripts/stable_swap_commit": "Stable/SwapCommitPaths",
        "scripts/stable_calc": "Stable/CalcPaths",
        "scripts/stable_pay": "Stable/PayPaths",
        "scripts/stable_entry": "Stable/SeedPaths", "scripts/stable_loop": "Stable/LoopPaths",
        "scripts/market_query": "Market/QuotePaths",
        "scripts/market_route": "Market/RoutePaths",
        "scripts/market_route_entry": "Market/RouteEntryPaths",
        "scripts/market_liquidity": "Market/LiquidityPaths",
        "scripts/stable_hint": "Stable/HintPaths", "scripts/stable_predicate": "Stable/PredicatePaths",
    }
    for spec, output in segments.items():
        run(sys.executable, "scripts/segments.py", "--spec", spec + ".json",
            "--output", f"Hence/{output}.lean", "--check")
    inference_suite()
    lean_suite((file,) for file in sorted((ROOT / "tests").glob("*.lean")))
    with TemporaryDirectory(dir=WORK) as folder:
        tmp = Path(folder)
        audit(tmp)
        with ThreadPoolExecutor(max_workers=3) as jobs:
            cells = jobs.submit(cell_suite) if args.bundle else None
            trace = jobs.submit(run, sys.executable, "scripts/liquidity_trace.py",
                                "examples/liquidity/traders.json", "--receipts",
                                "--output", WORK / "LiquidityTrace") if args.bundle else None
            bundle = jobs.submit(run, sys.executable, "scripts/fixed.py", "examples/tokens/StableB.hence",
                                 "--stable") if args.bundle else None
            formula_suite(tmp)
            run(sys.executable, "bench/report.py", "--offline")
            run(sys.executable, "bench/quota.py", "--offline")
            run(sys.executable, "bench/flash_compare.py", "--offline")
            run(sys.executable, "bench/token_proxy_compare.py", "--offline")
            run(sys.executable, "bench/auto_affine.py", "--offline")
            mutation(tmp)
            if bundle:
                market = WORK / "Market"
                run(sys.executable, "scripts/verify_market.py", "examples/historical", market,
                    *([] if market.exists() else ["--export"]))
                pool = WORK / "ThreePool"
                run(sys.executable, "-B", "scripts/verify_three_pool.py", "Hence/DSL/ThreePool", pool,
                    *([] if pool.exists() else ["--export"]))
                run(sys.executable, "-B", "scripts/three_pool_gas.py", "--runtime", pool / "runtime.hex",
                    "--export", WORK / "ThreePoolGas")
                run(sys.executable, "-B", "scripts/test_three_pool_limits.py")
                run(sys.executable, "scripts/test_inventory.py", "--output", WORK)
                run(sys.executable, "scripts/test_allowance.py")
                run(sys.executable, "scripts/library.py", "examples/libraries/PoolMath.hence",
                    "--controls", "--output", WORK / "PoolMath")
                run(sys.executable, "scripts/library.py", "examples/libraries/PoolMath.hence",
                    "--relative", "--controls", "--output", WORK / "RelativeMath")
                run(sys.executable, "scripts/test_binary_source.py")
                run(sys.executable, "scripts/test_library_fast.py")
                run(sys.executable, "scripts/test_pool_project.py")
                for label in ("Quote", "Proportional"):
                    run(sys.executable, "scripts/oracle.py", f"examples/oracle/{label}.hence",
                        "--at", "0x" + "22"*20, "--controls", "--output", WORK / label)
                run(sys.executable, "scripts/oracle.py", "examples/oracle/Pricing.hence",
                    "--library", "examples/libraries/PoolMath.hence",
                    "--sender", "0xf39fd6e51aad88f6f4ce6ab8827279cfffb92266",
                    "--controls", "--output", WORK / "Pricing")
                run(sys.executable, "scripts/place.py", "examples/libraries/PoolMath.hence",
                    "--method", "ratio", "--sender", "0xf39fd6e51aad88f6f4ce6ab8827279cfffb92266",
                    "--controls", "--output", WORK / "Ratio")
                run(sys.executable, "-B", "scripts/test_placement.py", "--pool", WORK / "PoolMath", "--wide")
                bundle.result()
                trace.result()
                cells.result()
                run(sys.executable, "-B", "scripts/engine_suite.py")
                run(sys.executable, "-B", "bench/auto_grant.py", WORK / "Grant")
                run(sys.executable, "-B", "scripts/test_view_router.py", "--controls", "--wide")
                run(sys.executable, "-B", "scripts/test_view_link.py", "--controls", "--wide")
                run(sys.executable, "-B", "scripts/test_view_constructor.py")
                run(sys.executable, "-B", "scripts/test_library_forward.py", "--linear")


if __name__ == "__main__":
    main()
