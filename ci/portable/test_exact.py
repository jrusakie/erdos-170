"""Exact boundary and corruption tests. No sampled or synthetic data is used as evidence."""
from pathlib import Path
import copy
from fractions import Fraction as Q
import sys
import unittest
sys.path.insert(0, str(Path(__file__).resolve().parent))
import exact


class Boundaries(unittest.TestCase):
    def test_rounding(self):
        self.assertEqual(exact.rounding((Q("1.241"),Q("1.244")), "1.24"), Q(".001"))
        # Both endpoints of the rounding cell are excluded, independently of tie rules.
        for left, right in [("1.235","1.24"),("1.24","1.245"),("1.2351","1.246"),
                            ("1.233","1.234"),("1.242","1.241")]:
            with self.assertRaises(ValueError):
                exact.rounding((Q(left),Q(right)), "1.24")

    def test_ball(self):
        self.assertEqual(exact.ball("[1.2 +/- 3e-4]"),(Q("1.1997"),Q("1.2003")))
        for text in ["[1.2 +/- -1e-4]", "[1.2 +/- 3e-4] other", "[1.2 +/- nan]"]:
            with self.assertRaises(ValueError):
                exact.ball(text)

    def test_integral(self):
        # A constant 1 on [1/14,1], with a linear term on the first piece.
        c = [["1"] + ["0"]*27 for _ in range(13)]
        x = dict(a="1", b="1/14", n=28, breaks=[[i,14] for i in range(1,15)],
                 h=copy.deepcopy(c), w=copy.deepcopy(c), p=c)
        x["h"][0][1] = "2"
        x["w"][0][1] = "3"
        self.assertEqual(exact.integral(x), (Q(1,14), Q(27,14)))
        x["h"][0][0] = "2"
        self.assertEqual(exact.integral(x), (Q(1,7), Q(2)))
        x["breaks"][1] = x["breaks"][0]
        with self.assertRaises(ValueError):
            exact.integral(x)


if __name__ == "__main__":
    unittest.main()
