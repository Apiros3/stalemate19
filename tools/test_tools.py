"""Small regression tests for the generator and checkpoint protocol, without Lean."""

from pathlib import Path
from tempfile import TemporaryDirectory
from types import SimpleNamespace
import unittest

from build import ROOT, digest, record, validate
import forest
import replay


class GenerationTests(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.directory = Path(tmp.name)
        self.plan = self.directory / "plan.txt"
        self.plan.write_text("0 4\n0 1 2\n18 2\n")
        self.options = SimpleNamespace(
            directory=self.directory,
            plan=self.plan,
            root=[],
            span=1,
            pack=2,
            no_archive=False,
            direct_batches=[18],
            check_only=False,
            worker=False,
            shard=None,
            join_only=False,
            archive=self.directory,
            loader=self.directory,
            resume=True,
        )

    def test_exact_intervals_and_direct_batch(self):
        a = self.options
        widths, fees = forest.plan(a)
        slices = list(forest.ordered_slices(a, widths, fees, ()))
        self.assertEqual(
            [(p, i) for (p, i, _), _, _ in slices[:5]],
            [((0,), 0), ((0, 1), 0), ((0, 1), 1), ((0,), 2), ((0,), 3)],
        )
        self.assertEqual(len(slices), 24)
        self.assertEqual([use for _, _, use in slices], [True] * 22 + [False] * 2)
        tasks, leaves, levels = forest.schedule(a)
        self.assertEqual(len(leaves), 12)
        self.assertEqual(levels[0], ["SprintForest"])
        self.assertIn("LeastStalemate 19", tasks["SprintForest"]["source"])
        self.assertIn("Replay.oddReference", tasks["SprintNode_0"]["source"])
        self.assertIn("direct ", tasks["SprintNode_18"]["source"])
        self.assertNotIn("Replay", tasks["SprintNode_18"]["source"])

    def test_invalid_plan(self):
        for text in ["0 1\n0 1 3\n", "0 2\n0 2\n", "19 1\n", "0 -3\n"]:
            with self.subTest(text=text):
                self.plan.write_text(text)
                with self.assertRaises(ValueError):
                    forest.schedule(self.options)

    def test_strict_resume(self):
        a = self.options
        a.no_archive = True
        tasks, leaves, _ = forest.schedule(a)
        a.check_only = True
        runner = forest.Runner(a, tasks, "build-one")
        n = leaves[0]
        obj = self.directory / (n + ".olean")
        obj.write_bytes(b"fixture")
        (self.directory / (n + ".stamp")).write_text(runner.keys[n] + " " + digest(obj))
        self.assertEqual(runner.check(n, require=True), "reused")
        with self.assertRaises(ValueError):
            forest.Runner(a, tasks, "build-two").check(n, require=True)
        obj.write_bytes(b"changed")
        with self.assertRaises(ValueError):
            runner.check(n, require=True)
        (self.directory / (n + ".lean")).write_text("-- changed\n")
        with self.assertRaises(ValueError):
            forest.schedule(a)

    def test_phase_hashes(self):
        path = self.directory / "rows.olean"
        stamp = self.directory / "replay.json"
        path.write_bytes(b"original")
        record(stamp, "build1", [path])
        validate(stamp, "build1", [path])
        with self.assertRaises(RuntimeError):
            validate(stamp, "build2", [path])
        path.write_bytes(b"modified")
        with self.assertRaises(RuntimeError):
            validate(stamp, "build1", [path])

    def test_archive_blocks(self):
        a = self.options
        a.size, a.emit, a.plain, a.mode = 2, True, False, "bitboard"
        a.odd, a.even = self.directory / "odd", self.directory / "even"
        for n, path in [(17, a.odd), (18, a.even)]:
            with (ROOT / "data" / f"window{n}.txt").open() as source:
                path.write_text("".join(next(source) for _ in range(5)))
        replay.Tree(a).generate()
        order = (self.directory / "order.txt").read_text().splitlines()
        self.assertEqual((len(order), order[-1]), (11, "Replay"))
        self.assertIn("rows.length=5", (self.directory / "Branch17B00001.lean").read_text())
        a.even.write_text("0 0\n")
        with self.assertRaises(ValueError):
            replay.Tree(a).generate()


if __name__ == "__main__":
    unittest.main()
