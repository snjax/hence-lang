"""Exercise staging, policy separation and failure propagation without Lean."""
from pathlib import Path
from tempfile import TemporaryDirectory
from threading import Barrier
import unittest
from unittest.mock import call, patch

from trust_pipeline import fixed_packages, pipeline, views


class Pipeline(unittest.TestCase):
    def test_one_lookahead_and_ordered_checks(self):
        together = Barrier(2, timeout=10)
        prepared = []
        checked = []

        def prepare(job):
            prepared.append(job)
            if job > 0:
                together.wait()
            return str(job)

        def check(job, files):
            if job < 2:
                together.wait()
            self.assertEqual(prepared, list(range(min(job + 2, 3))))
            checked.append((job, files))

        pipeline(iter(range(3)), prepare, check)
        self.assertEqual(checked, [(0, "0"), (1, "1"), (2, "2")])

    def test_proposal_and_replay_failures_abort(self):
        for broken in ("prepare", "check"):
            with self.subTest(broken=broken):
                checked = []

                def prepare(job):
                    if broken == "prepare" and job == 1:
                        raise ValueError("proposal")
                    return job

                def check(job, files):
                    checked.append(job)
                    if broken == "check":
                        raise SystemExit("replay")

                with self.assertRaises(ValueError if broken == "prepare" else SystemExit):
                    pipeline(range(4), prepare, check)
                self.assertEqual(checked, [0])


class Fixed(unittest.TestCase):
    def setUp(self):
        folder = TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.root = Path(folder.name)
        self.src = self.root / "Asset.lean"
        self.src.write_text("contract")
        self.jobs = [(self.src, self.root / "A", "z3", True),
                     (self.src, self.root / "B", "cvc5", False)]
        self.enterContext(patch.object(views, "workers", return_value=2))
        self.build = self.enterContext(patch.object(views, "build_modules"))
        self.generate = self.enterContext(patch.object(
            views, "generate_package", side_effect=self.propose))

    def propose(self, action, path, directory, policy, program, *, mixed_built):
        self.build.assert_called_once_with(*views.MIXED)
        self.assertTrue(mixed_built)
        self.assertEqual(program, "contract")
        if action == "verify":
            self.assertTrue(all((bundle / "trust.json").is_file() for _, bundle, *_ in self.jobs))
        return {"abi.json": "[]", "creation.hex": "00", "runtime.hex": "01"}

    def test_standalone_recheck_is_fresh(self):
        def replay(files, policy):
            return {"policy": policy}
        with patch.object(views, "replay", side_effect=replay) as audit:
            fixed_packages(iter(self.jobs))
        self.assertEqual([(c.args[0], c.args[3]) for c in self.generate.call_args_list],
                         [("build", "z3"), ("build", "cvc5"), ("verify", "z3")])
        self.assertEqual([c.args[1] for c in audit.call_args_list], ["z3", "cvc5", "z3"])

    def test_changed_receipt_rejected(self):
        with patch.object(views, "replay", side_effect=[{}, {}, {"extra": 1}]):
            with self.assertRaisesRegex(ValueError, "trust.json differs"):
                fixed_packages(self.jobs)

    def test_disjoint_outputs(self):
        first, second = self.jobs
        alias = self.root / "alias"
        alias.symlink_to(first[1])
        for conflict in (first[1], alias, first[1] / "nested"):
            with self.assertRaisesRegex(ValueError, "disjoint"):
                fixed_packages([first, (self.src, conflict, *second[2:])])
        self.build.assert_not_called()

    def test_small_host(self):
        first, second = self.jobs
        with patch.object(views, "workers", return_value=1), patch.object(views, "run") as run:
            fixed_packages(self.jobs)
        self.assertEqual(run.call_args_list, [call("build", *first[:3]), call("verify", *first[:3]),
                                             call("build", *second[:3])])
        self.build.assert_not_called()


if __name__ == "__main__":
    unittest.main()
