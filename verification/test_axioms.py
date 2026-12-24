import unittest
from check_axioms import ALLOWED, CORE, parse, targets


class AuditTests(unittest.TestCase):
    def test_reports(self):
        ok = "'T' depends on axioms: [propext,\n Classical.choice, Quot.sound]\n"
        self.assertEqual(set(parse(ok, ["T"])["T"]), ALLOWED)
        self.assertEqual(parse("'T' does not depend on any axioms", ["T"]), {"T": []})
        for output in ("", ok + ok, ok + ok.replace("'T'", "'U'"),
                       ok.replace("propext", "sorryAx"), ok.replace("propext", "Extra.assumption")):
            with self.subTest(output=output), self.assertRaises(SystemExit):
                parse(output, ["T"])

    def test_coverage(self):
        cfg = dict(theorem_names=list(CORE), permitted_axioms=list(ALLOWED))
        src = "import HPTBW\n" + "".join("#print axioms " + t + "\n" for t in CORE)
        targets(cfg, src)
        for change in (dict(theorem_names=list(CORE)[1:]),
                       dict(permitted_axioms=list(ALLOWED) + ["sorryAx"])):
            with self.assertRaises(SystemExit):
                targets({**cfg, **change}, src)
        with self.assertRaises(SystemExit):
            targets(cfg, "import HPTBW\n")


if __name__ == "__main__":
    unittest.main()
