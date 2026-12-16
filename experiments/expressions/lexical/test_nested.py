import unittest
from nested import read, trace, keys, Index


class TestNested(unittest.TestCase):
    def test_snapshot_charge(self):
        from charges import prices

        sites = {(2, 1): ((1,), "x"), (2, 3): ((1,), "x")}
        old = Index(sites, {})
        self.assertEqual(prices(sites, None, old), [12, 12, 12, 12, 12, 12, 18])
        key = 1, "x"
        new = old.write(key, 1, suffix=True)
        # One path. Pool reads its old link, interns three fields and writes
        # one link. A retained flat version copies two fields per slot.
        self.assertEqual(prices(sites, old, new, key), [8, 6, 22, 13, 26, 17, 20])
        self.assertEqual(prices(sites, old, new, key, False), [8, 6, 14, 9, 18, 13, 20])

    def test_equal_answer(self):
        old = Index(*read())
        site = (8, 21)
        imported = (1, 15)
        key = ((7, 26), "Rational")
        alias = old.write(key, imported, suffix=True)
        row = alias.diagnostic(old, site)
        self.assertEqual(old.get(site)[-1], row["answer"])
        self.assertTrue(row["different"])
        self.assertFalse(row["answer_changed"])
        removed = alias.write(((0, 0), "Rational"), None, suffix=True)
        self.assertFalse(removed.diagnostic(alias, site)["rechecked"])
        self.assertTrue(removed.diagnostic(alias, (16, 28))["answer_changed"])
        exposed = removed.write(key, None, suffix=True)
        self.assertIsNone(exposed.diagnostic(removed, site)["answer"])

    def test_diagnostics(self):
        sites, env = read("transfer")
        initial = Index(sites, env)
        edit = ((8, 11), "x")
        removed = initial.write(edit, None, suffix=True)
        self.assertEqual(removed.diagnostic(initial, (7, 42))["answer"], (7, 11))
        self.assertFalse(removed.diagnostic(initial, (7, 42))["rechecked"])
        here = removed.diagnostic(initial, (8, 42))
        self.assertTrue(here["rechecked"] and here["different"])
        self.assertEqual(here["at"], (8, 42))
        self.assertEqual(here["name"], "x")
        self.assertIsNone(here["answer"])
        self.assertEqual(here["reads"][1], ((8, 11), None))
        self.assertEqual(here["reads"][-1], ((0, 0), None))
        same = initial.write(edit, (8, 11)).diagnostic(initial, (8, 42))
        self.assertTrue(same["rechecked"])
        self.assertFalse(same["different"])

    def test_paths(self):
        sites, env = read()
        def at(point, name):
            path, token = sites[point]
            self.assertEqual(token, name)
            return path

        t = at((8, 57), "t")
        self.assertEqual(t, at((8, 69), "t"))
        self.assertEqual(trace(t, "t", env), ((8, 19),))
        self.assertNotIn((8, 19), at((8, 21), "Rational"))
        self.assertNotIn((8, 19), at((13, 8), "agree"))
        a, b = at((10, 26), "b"), at((17, 28), "b")
        self.assertEqual(trace(a, "b", env)[-1], (9, 6))
        self.assertEqual(trace(b, "b", env)[-1], (16, 18))
        c, d = at((10, 30), "point"), at((10, 63), "point")
        self.assertEqual(c, d)
        self.assertNotIn((9, 6), at((9, 8), "Box"))
        self.assertNotIn((16, 8), at((18, 4), "common"))
        self.assertEqual(trace(d, "point", env)[-1][0], 1)

    def test_original_bindings(self):
        for project in ("enclosure", "transfer"):
            sites, env = read(project)
            for point, (path, name) in sites.items():
                self.assertNotEqual(trace(path, name, env)[-1], "stop", (project, point, name))

    def test_split(self):
        sites, env = read()
        a, b = (8, 21), (16, 28)
        old = Index(sites, env)
        self.assertEqual((len(sites), len(old.links), len(old.pool)), (124, 68, 62))
        self.assertEqual(len(old.changed), len(old.links))
        self.assertIs(old.get(a), old.get(b))
        self.assertNotEqual(keys(*sites[a], old.get(a)), keys(*sites[b], old.get(b)))
        d = ((7, 26), "Rational")
        new = old.write(d, (7, 26))
        self.assertEqual(new.get(a), ((7, 26),))
        self.assertEqual(new.get(b), old.get(b))
        self.assertEqual(old.get(a)[-1], (1, 15))
        self.assertEqual(len(new.pool), 63)
        back = new.write(d, None)
        self.assertIs(back.get(a), back.get(b))
        miss = new.write(((0, 0), "Rational"), None)
        self.assertEqual(miss.get(b)[-1], "stop")
        self.assertEqual(miss.get(a), new.get(a))
        self.assertEqual(miss.write(d, None).get(a)[-1], "stop")

    def test_retained(self):
        sites, env = read()
        initial = Index(sites, env)
        index = initial
        ref = env.copy()
        for cell, target in [(((7, 26), "Rational"), (7, 26)), (((0, 0), "Rational"), None),
                             (((7, 26), "Rational"), None), (((0, 0), "Rational"), (1, 15)),
                             (((0, 0), "Rational"), (1, 15)), (((8, 19), "unused"), (8, 19))]:
            ref[cell] = target
            expected = {k for k in set(sites.values()) if cell in keys(*k, index.links[k])}
            index = index.write(cell, target)
            self.assertEqual(set(index.changed), expected)
            self.assertEqual(len(index.changed), len(expected))
            for site, (path, name) in sites.items():
                self.assertEqual(index.get(site), trace(path, name, ref))
                self.assertEqual(initial.get(site), trace(path, name, env))
            self.assertEqual(len(index.pool), len(set((name, index.get(site))
                                                      for site, (_, name) in sites.items())))

    def test_edit_sharing(self):
        sites, env = read()
        initial = Index(sites, env)
        edge = ((0, 0), "Box")
        missing = initial.write(edge, None)
        self.assertLess(missing.runs, len(missing.changed))
        self.assertEqual(missing.runs, len({path.index((0, 0)) for path, _ in missing.changed}))
        for loc, (path, name) in sites.items():
            self.assertEqual(missing.get(loc), trace(path, name, missing.env))
        self.assertEqual(initial.write(((9, 6), "fresh"), None).runs, 0)

    def test_scope_tree(self):
        with self.assertRaisesRegex(ValueError, "multiple parents"):
            Index({(1,1): ((1,2), "x"), (1,2): ((1,3), "x")}, {})
        with self.assertRaisesRegex(ValueError, "cycle"):
            Index({(1,1): ((1,2,1), "x")}, {})

    def test_all_forks(self):
        sites, env = read()
        initial = Index(sites, env)
        touched = visits = changed = 0
        for frame in {i for path, name in sites.values() for i in path}:
            for word in {name for path, name in sites.values()}:
                key = frame, word
                value = None if key in env else (999, 999)
                new = initial.write(key, value)
                packed = initial.write(key, value, suffix=True)
                self.assertEqual(packed.runs, int(bool(new.changed)))
                for where, label in sites.items():
                    record = trace(*label, new.env)
                    self.assertEqual(new.get(where), record)
                    self.assertEqual(packed.get(where), record)
                    differs = initial.get(where) != record
                    self.assertEqual(differs, key in keys(*label, initial.get(where)))
                    changed += int(differs)
                touched += len(new.changed)
                visits += new.runs
        self.assertEqual((changed, touched, visits), (631, 337, 319))

    def test_transfer(self):
        sites, env = read("transfer")
        initial = Index(sites, env)
        frame = 8, 11
        removed = initial.write((frame, "x"), None, suffix=True)
        new = removed.write((frame, "z"), frame, suffix=True)
        self.assertEqual((len(removed.changed), removed.runs, new.runs), (2, 1, 0))
        self.assertEqual([i for i in sites if initial.get(i) != new.get(i)],
                         [(8, 28), (8, 42), (8, 48)])
        for col in (28, 42, 48):
            self.assertEqual(initial.get((8, col))[-1], frame)
            self.assertEqual(new.get((8, col))[-1], "stop")
            self.assertEqual(new.get((7, col))[-1], (7, 11))
        for i in (7, 8):
            for col in (51, 53):
                self.assertEqual(new.get((i, col))[-1], (i, 23))


if __name__ == "__main__":
    unittest.main()
