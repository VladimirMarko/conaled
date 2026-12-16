import unittest
from nested import Index, read, trace

class TestMove(unittest.TestCase):
    def test_siblings(self):
        from move import transplant, Span
        old = Index(*read("transfer"))
        source = Span((7, 17), (7, 56))
        target = Span((8, 17), (8, 56))
        graft = transplant(old, source, target)
        moved = graft.index
        for col in (28, 42, 48):
            self.assertEqual(moved.get((8, col))[-1], (8, 11))
            self.assertEqual(old.get((7, col))[-1], (7, 11))
        for name, binder in [('P', (2, 25)), ('u', (7, 23))]:
            uses = [loc for loc, (_, n) in moved.sites.items() if n == name]
            self.assertTrue(uses)
            self.assertTrue(all(moved.get(loc)[-1] == binder for loc in uses))
        lost = moved.write(((8, 11), 'x'), None)
        for loc, (path, name) in moved.sites.items():
            self.assertEqual(lost.get(loc), trace(path, name, lost.env))
            self.assertEqual(lost.get(loc)[-1] == 'stop', name == 'x')

    def test_relocation(self):
        from move import transplant, Span
        old = Index(*read("transfer"))
        moved = transplant(old, Span((7, 17), (7, 56)), Span((8, 17), (8, 56)))
        self.assertEqual(set(moved.searches), {"P", "x", "pair"})
        same = moved.diagnostic(old, (8, 42))
        self.assertEqual(same["from"], (7, 42))
        self.assertEqual(same["old"], (7, 11))
        self.assertEqual(same["new"], (8, 11))
        local = moved.diagnostic(old, (8, 51))
        self.assertEqual(local["old"], local["new"])
        self.assertEqual(local["new"], (7, 23))
        self.assertEqual(local["binder_at"], (8, 23))
        external = moved.diagnostic(old, (8, 40))
        self.assertEqual(external["old"], external["new"])
        self.assertNotEqual(external["before"], external["after"])
        self.assertEqual(external["binder_at"], (2, 25))

    def test_follow(self):
        from move import transplant, Span
        original = Index(*read("transfer"))
        source, target = Span((7, 17), (7, 56)), Span((8, 17), (8, 56))
        masked = original.write(((7, 11), "P"), (7, 11))
        lifted = transplant(masked, source, target)
        self.assertEqual(masked.get((7, 40))[-1], (7, 11))
        self.assertEqual(lifted.index.get((8, 40))[-1], (2, 25))
        self.assertEqual(original.get((7, 40))[-1], (2, 25))
        for line, count in ((7, 0), (8, 3)):
            edit = (line, 11), "P"
            updated = lifted.index.write(edit, (line, 11))
            self.assertEqual(len(updated.checked), count)
            for loc, (path, name) in updated.sites.items():
                self.assertEqual(updated.get(loc), trace(path, name, updated.env))
        removed = updated.write(((2, 25), "P"), None)
        self.assertEqual(removed.checked, [])
        hidden = removed.write(((8, 11), "P"), None)
        self.assertEqual(hidden.get((8, 40))[-1], "stop")
        self.assertEqual(removed.get((8, 40))[-1], (8, 11))
        self.assertEqual(lifted.index.get((8, 40))[-1], (2, 25))

    def test_invalid(self):
        from move import transplant, Span
        old = Index(*read("transfer"))
        original = Span((7, 17), (7, 56))
        empty = Span((15, 2), (15, 9))
        for source, target in [(original, original), (original, Span((7, 44), (8, 56))),
                              (original, empty), (empty, original)]:
            with self.subTest(source=source, target=target):
                with self.assertRaises(ValueError):
                    transplant(old, source, target)

    def test_enclosure(self):
        from move import transplant, Span
        old = Index(*read("enclosure"))
        source, target = Span((8, 12), (8, 73)), Span((18, 3), (18, 36))
        moved = transplant(old, source, target)
        lost = []
        for here, (path, name) in moved.index.sites.items():
            record = moved.index.get(here)
            self.assertEqual(record, trace(path, name, old.env))
            diag = moved.diagnostic(old, here)
            if name == "t":
                self.assertEqual(diag["binder_at"], (18, 10))
                self.assertEqual(diag["new"], diag["old"])
            if record[-1] == "stop":
                lost.append(name)
                self.assertIsNone(diag["new"])
                self.assertIsNotNone(diag["old"])
        self.assertEqual(lost, ["p", "q"])

    def test_after_write(self):
        from move import transplant, Span
        old = Index(*read("transfer"))
        graft = transplant(old, Span((7, 17), (7, 56)), Span((8, 17), (8, 56)))
        lost = graft.write(((8, 11), "x"), None)
        diag = lost.diagnostic(old, (8, 42))
        self.assertEqual(diag["old"], (7, 11))
        self.assertIsNone(diag["new"])
        self.assertIsNone(diag["binder_at"])
        self.assertEqual(graft.diagnostic(old, (8, 42))["new"], (8, 11))
        self.assertTrue(diag["unresolved"])
        self.assertEqual(len(diag["after"]), len(lost.index.sites[(8, 42)][0]))

    def test_writes_in_either_order(self):
        from move import transplant, Span
        for name, source, target in [
            ("transfer", Span((7, 17), (7, 56)), Span((8, 17), (8, 56))),
            ("enclosure", Span((8, 12), (8, 73)), Span((18, 3), (18, 36))),
        ]:
            old = Index(*read(name))
            moved = transplant(old, source, target)
            frames = {frame for path, _ in old.sites.values() for frame in path}
            words = {word for _, word in moved.index.sites.values()}
            trials = rechecks = changes = 0
            for frame in frames:
                for word in words:
                    cell = frame, word
                    for value in (None, frame, old.env.get(cell)):
                        after = moved.write(cell, value).index
                        trials += 1
                        rechecks += len(after.checked)
                        before = transplant(old.write(cell, value), source, target).index
                        env = {**old.env, cell: value}
                        for point, (path, spelling) in moved.index.sites.items():
                            original = trace(path, spelling, old.env)
                            self.assertEqual(moved.index.get(point), original)
                            expected = trace(path, spelling, env)
                            self.assertEqual(before.get(point), expected)
                            self.assertEqual(after.get(point), expected)
                            touched = spelling == word and frame in path[:len(original)]
                            self.assertEqual(point in after.checked, touched)
                            changes += int(original[-1] != expected[-1])
            counts = (192, 60, 21) if name == "transfer" else (306, 171, 62)
            self.assertEqual((trials, rechecks, changes), counts)

    def test_cli(self):
        from move import transfer
        events = transfer()
        self.assertEqual(len(events), 9)
        lost = [event for event in events if event["unresolved"]]
        self.assertEqual([e["from"] for e in lost], [(7, 28), (7, 42), (7, 48)])
        self.assertEqual([e["to"] for e in lost], [(8, 28), (8, 42), (8, 48)])
        self.assertTrue(all(e["rechecked"] and e["moved"] == (8, 11) for e in lost))
        self.assertFalse(any(e["rechecked"] for e in events if not e["unresolved"]))


if __name__ == "__main__":
    unittest.main()
