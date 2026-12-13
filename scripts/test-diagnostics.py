"""Exercise the diagnostic command and saved evidence through their public interfaces."""
from concurrent.futures import ThreadPoolExecutor
import json
import signal
import time
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

CLI = [sys.executable, str(Path(__file__).with_name('diagnostics.py').resolve())]


class Diagnostics(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)

    def call(self, *args):
        return subprocess.run([*CLI, *args], capture_output=True)

    def capture(self, program, *options):
        result = self.call('run', self.root, '--candidate', 'trial', *options,
                           '--', sys.executable, '-c', program)
        self.assertTrue(result.stdout, result.stderr)
        return result.returncode, json.loads(result.stdout)

    def test_complete_log(self):
        status, report = self.capture("print('done')")
        self.assertEqual(status, 0)
        self.assertEqual(report['candidate'], 'trial')
        self.assertGreater(report['seconds'], 0)
        self.assertEqual(Path(report['log']).read_bytes(), b'done\n')
        self.assertEqual(self.call('read', report['log']).stdout, b'done\n')

    def test_compact_diagnostics(self):
        text = ('Foo.lean:3:2: warning: This simp argument is unused\n' +
                'progress\n' * 200 + 'Foo.lean:4:8: error: bad\n  expected Nat\n')
        status, report = self.capture(f'import sys; sys.stderr.write({text!r}); sys.exit(7)')
        self.assertEqual(status, 7)
        self.assertEqual(report['warnings'], {'unused-simp-argument': 1})
        self.assertIn('Foo.lean:4:8: error: bad', report['preview'])
        self.assertIn('  expected Nat', report['preview'])
        self.assertLess(len(json.dumps(report)), len(text))
        self.assertEqual(self.call('read', report['log'], '--lines', '201:202').stdout,
                         b'progress\nFoo.lean:4:8: error: bad\n')
    def test_incomplete_evidence(self):
        status, report = self.capture("print('unfamiliar'); raise SystemExit(9)")
        self.assertEqual(status, 9)
        self.assertIn('unfamiliar', report['preview'])
        log = Path(report['log'])
        log.write_bytes(b'un')
        self.assertNotEqual(self.call('read', log).returncode, 0)
        log.unlink()
        self.assertNotEqual(self.call('read', log).returncode, 0)
    def test_timeout_and_parallel_warnings(self):
        status, report = self.capture('import time; time.sleep(10)', '--timeout', '0.2')
        self.assertEqual(status, 124)
        self.assertTrue(report['timed_out'])
        with ThreadPoolExecutor(2) as pool:
            runs = list(pool.map(self.capture, ["print('warning: unknown')"] * 2))
        self.assertEqual(len({r['log'] for _, r in runs}), 2)
        for status, report in runs:
            self.assertEqual(status, 0)
            self.assertEqual(report['warnings'], {'other': 1})
    def test_silent_failure_and_truncated_preview(self):
        status, report = self.capture('raise SystemExit(6)')
        self.assertEqual(status, 6)
        self.assertTrue(report['no_diagnostic'])
        status, report = self.capture("print('error: ' + 'x' * 1000); print('progress\\n' * 100)")
        self.assertEqual(status, 0)
        self.assertTrue(report['abbreviated'])
        self.assertEqual(report['line_numbers'][0], 1)
        self.assertEqual(self.call('read', report['log'], '--lines', '1:1').stdout,
                         b'error: ' + b'x' * 1000 + b'\n')
    def test_integrity_rebuilds_survive_preview_limits(self):
        text = ('error: example\n' * 40 +
                'Integrity guard: rebuilding A (missing output)\n' * 50 +
                'Integrity guard: rebuilding B (output mismatch: B.olean)\n' +
                'progress\n' * 100)
        status, report = self.capture(f'print({text!r})')
        self.assertEqual(status, 0)
        self.assertEqual(report['rebuilds'], 51)
        self.assertEqual(report['first_rebuild'], 41)
        self.assertEqual(report['mismatches'], 1)
        self.assertEqual(report['first_mismatch'], 91)
        self.assertIn('Integrity guard: rebuilding B (output mismatch: B.olean)', report['preview'])
    def test_termination_stops_writer(self):
        ready, done = self.root / 'ready', self.root / 'done'
        program = f"""
import signal, sys, time
from pathlib import Path
def finish(*_):
    Path({str(done)!r}).touch()
    sys.exit(0)
signal.signal(signal.SIGTERM, finish)
Path({str(ready)!r}).touch()
time.sleep(3)
"""
        with subprocess.Popen([*CLI, 'run', self.root, '--candidate', 'fixture',
                               '--', sys.executable, '-c', program],
                              stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL) as proc:
            for _ in range(200):
                if ready.exists():
                    break
                time.sleep(.01)
            self.assertTrue(ready.exists())
            proc.terminate()
            self.assertEqual(abs(proc.wait(timeout=5)) % 128, signal.SIGTERM)
            self.assertTrue(done.exists())

if __name__ == '__main__':
    unittest.main()
