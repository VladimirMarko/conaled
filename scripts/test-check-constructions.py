"""Run the offline constructions check against files on disk."""
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
CHECK = ROOT / 'scripts/check-constructions.py'


class Index(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        (self.root / 'docs/agents').mkdir(parents=True)
        (self.root / 'README.md').write_text('[index](docs/constructions.md)')
        (self.root / 'AGENTS.md').write_text('[index](docs/constructions.md)\n[rules](docs/constructions.md#maintenance-and-review)')
        (self.root / 'docs/agents/completion.md').write_text('[rules](../constructions.md#maintenance-and-review)')
        self.index = self.root / 'docs/constructions.md'
        self.index.write_text(
            '# Index\n[Help](#maintenance-and-review) [Files](../docs/)\n'
            '| Task | Lean entry point and scope | Checked use |\n|---|---|---|\n'
            '| Fold | [`List.fold`](../Fold.lean) | [Example](../Demo.lean) |\n'
            '## Maintenance and review\n')
        self.source = self.root / 'Fold.lean'
        self.source.write_text('namespace List\ndef fold := 1\nend List\n')
        (self.root / 'Demo.lean').touch()

    def check(self, ok=True, root=None):
        result = subprocess.run([sys.executable, CHECK], cwd=root or self.root,
                                capture_output=True, text=True)
        self.assertEqual(result.returncode, 0 if ok else 1, result.stderr)
        return result.stderr

    def test_links(self):
        self.check()
        (self.root / 'Demo.lean').unlink()
        error = self.check(False)
        self.assertIn('docs/constructions.md:5:', error)
        self.assertIn('Demo.lean', error)

    def test_stale_headings_and_missing_entry_routes(self):
        self.index.write_text(self.index.read_text().replace('## Maintenance and review', '## Review'))
        (self.root / 'README.md').write_text('[index](docs/old.md)')
        error = self.check(False)
        for location in ('docs/constructions.md:2:', 'AGENTS.md:2:',
                         'docs/agents/completion.md:1:', 'README.md:'):
            self.assertIn(location, error)
        self.assertIn('#maintenance-and-review', error)

    def test_stale_names(self):
        self.source.write_text('namespace List\ndef foldNew := 1\nend List\n')
        error = self.check(False)
        self.assertIn('docs/constructions.md:5:', error)
        self.assertIn('List.fold', error)
        self.assertIn('Fold.lean', error)

    def test_matching_requires_a_public_declaration_in_the_right_namespace(self):
        self.source.write_text("""
namespace List
/- old /- nested -/
def fold := 1
-/
def note := "
theorem fold : True := trivial
"
private def fold := 1
end List
namespace Other
def fold := 2
end Other
""")
        self.assertIn('List.fold', self.check(False))
        self.source.write_text("namespace Root\nsection\n@[simp] theorem List.fold : True := trivial\nend\nend Root\n")
        self.check()

    def test_entry_cells_require_checked_names(self):
        self.index.write_text(self.index.read_text().replace('`List.fold`', 'Fold operation'))
        self.assertIn('docs/constructions.md:5:', self.check(False))

    def test_repository(self):
        self.check(root=ROOT)

    def test_missing_client_and_malformed_link(self):
        original = self.index.read_text()
        for replacement in ('[Example](../Demo.lean', 'example', '[Example](../docs/)'):
            with self.subTest(replacement=replacement):
                self.index.write_text(original.replace('[Example](../Demo.lean)', replacement))
                self.assertIn('docs/constructions.md:5:', self.check(False))

    def test_multiple_names_and_stale_section(self):
        self.index.write_text(self.index.read_text().replace('`List.fold`', '`List.fold`, `List.map`') +
                              '[Guide](../README.md#absent)\n')
        error = self.check(False)
        self.assertIn('List.map', error)
        self.assertIn('README.md#absent', error)

    def test_bad_route_cannot_hide_behind_valid_one(self):
        self.index.write_text(self.index.read_text() + '[More](../README.md\n')
        self.assertIn('docs/constructions.md:7:', self.check(False))

    def test_duplicate_short_name_is_ambiguous(self):
        self.index.write_text(self.index.read_text().replace('`List.fold`', '`fold`'))
        self.source.write_text(self.source.read_text() + 'def Other.fold := 1\n')
        self.assertIn('ambiguous', self.check(False))

    def test_no_rows(self):
        self.index.write_text('# Index\n## Maintenance and review\n')
        self.assertIn('no construction rows', self.check(False))

    def test_each_incoming_route_is_checked(self):
        guide = self.root / 'AGENTS.md'
        guide.write_text('[index](docs/constructions.md)\n'
                         '[maintenance and review rules](docs/construction.md#maintenance-and-review)')
        error = self.check(False)
        self.assertIn('AGENTS.md:2:', error)
        self.assertIn('construction.md', error)

    def test_explicit_universes(self):
        self.source.write_text('def List.fold.{u} (A : Type u) := A\n')
        self.check()

    def test_external_links_do_not_count_as_local_routes(self):
        guide = self.root / 'README.md'
        remote = '[Other](https://example.org/constructions.md)\n'
        guide.write_text(remote + guide.read_text())
        self.check()
        guide.write_text(remote)
        self.assertIn('missing link to docs/constructions.md', self.check(False))

    def test_review_hints_against_commit(self):
        for command in (['init', '-q'], ['add', '.'],
                        ['-c', 'user.name=Fixture', '-c', 'user.email=test@example.org',
                         'commit', '-qm', 'base']):
            subprocess.run(['git', *command], cwd=self.root, check=True)
        self.source.write_text(self.source.read_text().replace('1', '2'))
        (self.root / 'Demo.lean').write_text('-- changed client')
        (self.root / 'Fresh.lean').touch()
        (self.root / 'New.lean').touch()
        subprocess.run(['git', 'add', 'New.lean'], cwd=self.root, check=True)
        subprocess.run(['git', 'rm', '--cached', '-q', 'Demo.lean'], cwd=self.root, check=True)
        result = subprocess.run([sys.executable, CHECK, '--since', 'HEAD'], cwd=self.root,
                                capture_output=True, text=True)
        self.assertEqual(result.returncode, 0, result.stderr)
        for item in ('docs/constructions.md:5:', 'List.fold', 'Demo.lean',
                     'Fresh.lean', 'New.lean'):
            self.assertIn(item, result.stdout)
        self.assertNotIn('New Lean source: Demo.lean', result.stdout)
        bad = subprocess.run([sys.executable, CHECK, '--since', 'missing-base'],
                             cwd=self.root, capture_output=True, text=True)
        self.assertNotEqual(bad.returncode, 0)
        self.assertIn('missing-base', bad.stderr)


if __name__ == '__main__':
    unittest.main()
