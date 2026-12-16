from pathlib import Path
import unittest

import near


class TestNear(unittest.TestCase):
    def test_body(self):
        self.assertEqual(near.nearby(Path('failure')), [('ind', 27, 33)])

    def test_missing(self):
        self.assertEqual(near.enclosing({}, (1, 2, 3)), None)

    def test_nested(self):
        spans = {(1, 0, 18): (8, 5, "outer (application)"),
                 (1, 7, 16): (8, 11, "inner (application)"),
                 (1, 13, 14): (8, 17, "v")}
        self.assertEqual(near.enclosing(spans, (1, 13, 14)), ("inner", 8, 11))
        self.assertEqual(near.enclosing(spans, (1, 7, 16)), ("inner", 8, 11))
        self.assertIsNone(near.enclosing(spans, (1, 14, 15)))


if __name__ == "__main__":
    unittest.main()
