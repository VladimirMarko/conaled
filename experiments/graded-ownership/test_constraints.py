"""Public comparison, ownership, and reproduction controls for #776."""
import csv
from pathlib import Path
import subprocess
import sys
import unittest

from constraints import sample
from probe import Heap


class Comparison(unittest.TestCase):
    def test_bad_annotation_has_a_repair(self):
        term = ('+', 'x', ('*', 0, 'u'))
        args = term, (1,), 0, lambda p: 2
        self.assertEqual(sample(*args, False)[:2], ('invalid', 1))
        self.assertEqual(sample(*args, True)[:2], ('sat', 3))

    def test_scope_and_bounds_before_search(self):
        for term in [('write','x','u'), ('*',1,'u'), ('*',False,'u')]:
            self.assertEqual(sample(term, (1,), 0, lambda p: 0, True)[:2],
                             ('rejected', 0))
        self.assertEqual(sample(('*',0,'x'), (3,), 0, lambda p: 0, False)[:2],
                         ('rejected', 0))

    def test_uniform_parameter_and_incomplete_search(self):
        args = ('+', 'x', ('*', 0, 'u')), (0,), 1, lambda p: p[0], True
        self.assertEqual(sample(*args)[0], 'unsat')
        self.assertEqual(sample(*args, budget=1)[0], 'unknown')
        self.assertEqual(sample(*args, limit=0)[0], 'timeout')

    def test_numeric_halves_need_common_provenance(self):
        heap = Heap()
        x, y = heap.split(heap.alloc([0]))
        u, _ = heap.split(heap.alloc([1]))
        self.assertEqual(heap.get(x)[1] + heap.get(u)[1], 1)
        with self.assertRaisesRegex(ValueError, 'different provenance'):
            heap.join(x, u)
        restored = heap.join(x, y)
        heap.write(restored, 0, 2)
        self.assertEqual(heap.read(restored), (2,))
        self.assertEqual(heap.read(u), (1,))

    def test_reproduce_observations(self):
        root = Path(__file__).resolve().parent
        output = subprocess.check_output([sys.executable, root / 'constraints.py'], text=True)
        actual = list(csv.reader(output.splitlines()))
        with (root / 'results.csv').open() as stream:
            expected = list(csv.reader(stream))
        self.assertEqual(len(actual), 33)
        self.assertEqual(actual[0], expected[0])
        self.assertEqual([r[:4] for r in actual], [r[:4] for r in expected])
        for row in actual[1:]:
            self.assertEqual(len(row), 7)
            self.assertTrue(all(int(t) >= 0 for t in row[4:]))
