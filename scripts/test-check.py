#!/usr/bin/env python3
"""Exercise incremental and fresh verification with real Lean fixture projects."""

from pathlib import Path
import json
import os
import shutil
import subprocess
import tempfile
import tomllib
import unittest


ROOT = Path(__file__).resolve().parents[1]


class FreshVerification(unittest.TestCase):
    def setUp(self):
        self.directory = tempfile.TemporaryDirectory(prefix="conaled-check-")
        self.addCleanup(self.directory.cleanup)
        self.root = Path(self.directory.name)
        (self.root / "scripts").mkdir()
        (self.root / "Applications").mkdir()
        (self.root / ".lake").mkdir()
        (self.root / ".lake/packages").symlink_to(ROOT / ".lake/packages")
        (self.root / "lakefile.toml").write_text('name = "fixture"\n[[lean_lib]]\nname = "SquareApplications"\nglobs = ["SquareApplications", "Applications.+", "ProofAudit"]\n')
        config = self.root / "lakefile.toml"
        policy = tomllib.loads((ROOT / "lakefile.toml").read_text()).get("weakLeanArgs", [])
        config.write_text('weakLeanArgs = ' + json.dumps(policy) + '\n' + config.read_text())
        for name in ("check.sh", "lean-toolchain", "scripts/check.py", "scripts/project_sources.py", "scripts/verification_status.py", "scripts/lake_integrity.py", "scripts/LakeOutputHashes.lean", "scripts/LeanSourceInfo.lean"):
            shutil.copy2(ROOT / name, self.root / name)
        shutil.copy2(ROOT / "scripts/check-constructions.py", self.root / "scripts")
        (self.root / "docs/agents").mkdir(parents=True)
        index = "[index](docs/constructions.md)\n"
        rules = "[rules](docs/constructions.md#maintenance-and-review)"
        (self.root / "README.md").write_text(index)
        (self.root / "AGENTS.md").write_text(index + rules)
        (self.root / "docs/agents/completion.md").write_text(rules.replace("docs/", "../"))
        (self.root / "docs/Fixture.lean").write_text("def entry := 0\n")
        (self.root / "docs/constructions.md").write_text(
            "| Task | API | Use |\n|---|---|---|\n"
            "| Demo | [`entry`](Fixture.lean) | [use](Fixture.lean) |\n"
            "## Maintenance and review\n")
        self.write("SquareApplications", "import Applications.A\nimport Applications.B\n")
        self.write("Applications.A", "def a : Nat := 1\n")
        self.write("Applications.B", "def b : Nat := 2\n")
        self.write("ProofAudit", 'import SquareApplications\nimport Lean\nrun_cmd IO.FS.writeFile "audit-ran" "yes"\n')

    def write(self, module, source):
        (self.root / (module.replace(".", "/") + ".lean")).write_text(source)

    def check(self, *args, fresh=True, **overrides):
        env = os.environ.copy()
        env.update(overrides)
        # Caller search paths must not provide fixture project artifacts.
        env.pop("LEAN_PATH", None)
        return subprocess.run(["./check.sh", *(["--fresh"] if fresh else []), *args], cwd=self.root, env=env,
                              capture_output=True, text=True, timeout=45)

    def test_fresh_defaults_to_available_cpus_and_respects_jobs(self):
        for args, workers in [((), 12), (("--jobs", "4"), 4)]:
            with self.subTest(args=args):
                result = self.check(*args, PYTHON_CPU_COUNT="12")
                self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
                self.assertIn(f"with {workers} workers.", result.stdout)

    def test_quick_is_offline_and_keeps_receipts(self):
        record = self.root / ".lake/verification.json"
        record.write_text("untouched")
        result = self.check("--quick", fresh=False)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn("Quick", result.stdout)
        self.assertEqual(record.read_text(), "untouched")
        self.assertFalse((self.root / "audit-ran").exists())
        for mode in ("--fresh", "--clean", "--candidate", "--verify-candidate"):
            args = [mode, "HEAD"] if "candidate" in mode else [mode]
            self.assertEqual(self.check("--quick", *args, fresh=False).returncode, 2)

    def test_index_failure_stops_acceptance_and_invalidates_old_receipt(self):
        (self.root / "docs/Fixture.lean").write_text("def renamed := 0")
        record = self.root / ".lake/verification.json"
        for mode in ("--quick", "", "--clean", "--fresh"):
            with self.subTest(mode=mode):
                record.write_text("old")
                result = self.check(*([mode] if mode else []), fresh=False)
                self.assertEqual(result.returncode, 1)
                self.assertIn("docs/constructions.md:3:", result.stderr)
                self.assertEqual(record.exists(), mode == "--quick")
                self.assertFalse((self.root / "audit-ran").exists())

    def test_tooling_propagates_failure(self):
        # This minimal checkout has a valid index but lacks the regression suites.
        result = self.check("--tooling", fresh=False)
        self.assertEqual(result.returncode, 1)
        self.assertIn("test-check-constructions.py", result.stderr)
        self.assertFalse((self.root / "audit-ran").exists())
        self.assertEqual(self.check("--tooling", "--quick", fresh=False).returncode, 2)

    def test_quick_review_hints_require_explicit_mode(self):
        result = self.check("--quick", "--since", "HEAD", fresh=False)
        self.assertEqual(result.returncode, 1)
        self.assertIn("Cannot compare constructions", result.stderr)
        self.assertEqual(self.check("--since", "HEAD", fresh=False).returncode, 2)

    def commit_candidate(self):
        (self.root / ".gitignore").write_text(".lake/\naudit-ran\n__pycache__/\n")
        subprocess.run(["lake", "update"], cwd=self.root, check=True,
                       capture_output=True)
        for command in (["git", "init"], ["git", "config", "user.name", "Fixture"],
                        ["git", "config", "user.email", "fixture@example.invalid"],
                        ["git", "add", "."], ["git", "commit", "-m", "fixture"]):
            subprocess.run(command, cwd=self.root, check=True, capture_output=True)
        return subprocess.check_output(["git", "rev-parse", "HEAD"],
                                       cwd=self.root, text=True).strip()

    def test_import_after_module_documentation_fails_before_compilation(self):
        self.write("Applications.A", 'import Lean\nrun_cmd IO.FS.writeFile "compiled-too-early" "yes"\n')
        self.write("SquareApplications", "import Applications.A\n/-! Module documentation. -/\nimport Applications.B\n")
        result = self.check()
        self.assertNotEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn("import", result.stdout + result.stderr)
        self.assertIn("SquareApplications", result.stdout + result.stderr)
        self.assertFalse((self.root / "compiled-too-early").exists(), result.stdout + result.stderr)

    def test_new_root_module_is_included_by_the_real_audit(self):
        self.write("NewRoot", "private theorem rootPrivate : True := True.intro\ndef rootValue : Nat := 7\n")
        self.write("SquareApplications", "import NewRoot\nimport Applications.A\nimport Applications.B\n")
        audit = (ROOT / "ProofAudit.lean").read_text()
        self.write("ProofAudit", audit)
        # Lake requires new root modules to be registered in the library too.
        config = self.root / "lakefile.toml"
        config.write_text(config.read_text().replace('"ProofAudit"]', '"ProofAudit", "NewRoot"]'))
        for fresh in (True, False):
            with self.subTest(fresh=fresh):
                result = self.check(fresh=fresh)
                self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
                self.assertIn("NewRoot: 2 logical declarations", result.stdout)
                self.assertIn("Proof audit PASSED", result.stdout)

    def test_native_header_and_literal_syntax(self):
        self.write("SquareApplications", "module\npublic import\n  Applications.A\nmeta import Applications.B\n")
        self.write("Applications.A", '\n'.join([
            'module',
            '/- Outer /- sorry -/ axiom -/',
            '/-- unsafe partial admit native_decide -/',
            'def harmless := r##"embedded " sorry axiom"##',
            "def quoteChar : Char := '\"'",
            'notation "★" => (1 : Nat)',
            'example : ★ = 1 := rfl',
            'notation "⁻¹\'" => (1 : Nat)',
            'example : ⁻¹\' = 1 := rfl',
            'example : ((1, 2), 3).1.fst = 1 := rfl',
            '',
        ]))
        self.write("Applications.B", "module\ndef b : Nat := 2\n")
        result = self.check()
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertTrue((self.root / "audit-ran").exists())

    def test_native_source_policy_rejects_all_forbidden_constructs(self):
        cases = {
            "sorry": "theorem bad : False := by sorry\n",
            "admit": "theorem bad : False := by admit\n",
            "axiom": "axiom bad : False\n",
            "unsafe": "unsafe def bad : Nat := 1\n",
            "partial": "partial def bad : Nat := bad\n",
            "native_decide": "example : 1 = 1 := by native_decide\n",
            "debug.skipKernelTC": "set_option debug.skipKernelTC true\n",
        }
        for banned, source in cases.items():
            with self.subTest(construct=banned):
                self.write("Applications.A", source)
                result = self.check()
                self.assertNotEqual(result.returncode, 0, result.stdout + result.stderr)
                self.assertIn("Forbidden source construct", result.stdout + result.stderr)
                self.assertIn(banned, result.stdout + result.stderr)
                self.assertFalse((self.root / "audit-ran").exists())

    def test_candidate_record_is_bound_to_clean_commit(self):
        candidate = self.commit_candidate()
        result = self.check("--candidate", candidate, fresh=False)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        record = json.loads((self.root / ".lake/verification.json").read_text())
        self.assertEqual(record["candidate"], candidate)
        self.assertEqual(record["mode"], "incremental")
        result = self.check("--verify-candidate", candidate, fresh=False)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertNotIn("Building", result.stdout)
        self.write("Applications.A", "def a : Nat := 3\n")
        result = self.check("--verify-candidate", candidate, fresh=False)
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("clean", result.stderr)
        subprocess.run(["git", "restore", "Applications/A.lean"], cwd=self.root, check=True)
        subprocess.run(["git", "-c", "commit.gpgsign=false", "commit", "--allow-empty", "-m", "next"],
                       cwd=self.root, check=True, capture_output=True)
        result = self.check("--verify-candidate", "HEAD", fresh=False)
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("record", result.stderr)

    def test_candidate_rejects_edits_during_audit_and_clears_old_record(self):
        candidate = self.commit_candidate()
        result = self.check("--candidate", candidate)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertTrue((self.root / ".lake/verification.json").exists())
        self.write("ProofAudit", '''import SquareApplications
import Lean
run_cmd IO.FS.writeFile "Applications/A.lean" "def a : Nat := 999\\n"
''')
        subprocess.run(["git", "add", "ProofAudit.lean"], cwd=self.root, check=True)
        subprocess.run(["git", "commit", "-m", "mutating fixture"], cwd=self.root,
                       check=True, capture_output=True)
        result = self.check("--candidate", "HEAD")
        self.assertNotEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn("clean checkout", result.stderr)
        self.assertNotIn("PASS: all", result.stdout)
        self.assertFalse((self.root / ".lake/verification.json").exists())

    def test_candidate_rejects_untracked_inputs_and_ignored_lean_sources(self):
        candidate = self.commit_candidate()
        (self.root / "notes.txt").write_text("uncommitted")
        result = self.check("--candidate", candidate, fresh=False)
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("clean checkout", result.stderr)
        (self.root / "notes.txt").unlink()
        (self.root / ".git/info/exclude").write_text("Applications/Ignored.lean\n")
        self.write("Applications.Ignored", "def hidden : Nat := 0\n")
        result = self.check("--candidate", candidate, fresh=False)
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("tracked", result.stderr)

    def test_missing_malformed_records_and_failed_development_check(self):
        candidate = self.commit_candidate()
        record = self.root / ".lake/verification.json"
        for contents in (None, "{", "null", '{}'):
            if contents is not None:
                record.write_text(contents)
            result = self.check("--verify-candidate", candidate, fresh=False)
            self.assertNotEqual(result.returncode, 0)
            self.assertIn("No usable verification record", result.stderr)
        result = self.check("--candidate", candidate, fresh=False)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.write("Applications.A", "theorem admitted : False := by sorry\n")
        result = self.check(fresh=False)
        self.assertNotEqual(result.returncode, 0)
        self.assertFalse(record.exists())

    def test_candidate_rejects_dirty_or_wrong_revision_dependency(self):
        self.commit_candidate()
        packages = self.root / ".lake/packages"
        packages.unlink()
        dependency = packages / "fixturedep"
        dependency.mkdir(parents=True)
        (dependency / "source.txt").write_text("original")
        for command in (["git", "init"], ["git", "config", "user.name", "Fixture"],
                        ["git", "config", "user.email", "fixture@example.invalid"],
                        ["git", "add", "."], ["git", "commit", "-m", "dependency"]):
            subprocess.run(command, cwd=dependency, check=True, capture_output=True)
        revision = subprocess.check_output(["git", "rev-parse", "HEAD"],
                                           cwd=dependency, text=True).strip()
        manifest_path = self.root / "lake-manifest.json"
        manifest = json.loads(manifest_path.read_text())
        manifest["packages"] = [{"type": "git", "name": "fixturedep", "rev": revision}]
        manifest_path.write_text(json.dumps(manifest))
        subprocess.run(["git", "add", "lake-manifest.json"], cwd=self.root, check=True)
        subprocess.run(["git", "commit", "-m", "pin fixture dependency"], cwd=self.root,
                       check=True, capture_output=True)
        (dependency / "source.txt").write_text("modified")
        result = self.check("--candidate", "HEAD")
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("clean checkout", result.stderr)
        subprocess.run(["git", "add", "."], cwd=dependency, check=True)
        subprocess.run(["git", "commit", "-m", "different revision"], cwd=dependency,
                       check=True, capture_output=True)
        result = self.check("--candidate", "HEAD")
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("Dependency revision differs", result.stderr)

    def test_incremental_reuses_sources_but_reruns_audit_and_invalidates_imports(self):
        self.write("Applications.A", "def a : Nat := 7\n")
        self.write("Applications.B", "import Applications.A\nexample : a = 7 := rfl\n")
        for module, marker in (("Applications.A", "compilation-count"),
                               ("ProofAudit", "audit-count")):
            path = self.root / (module.replace(".", "/") + ".lean")
            original = path.read_text()
            path.write_text("import Lean\n" + original + f'''run_cmd do
  let path : System.FilePath := "{marker}"
  let previous ← if ← path.pathExists then IO.FS.readFile path else pure "0"
  IO.FS.writeFile path (toString (previous.toNat! + 1))
''')
        for expected in ("1", "2"):
            result = self.check(fresh=False)
            self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
            self.assertEqual((self.root / "compilation-count").read_text(), "1")
            self.assertEqual((self.root / "audit-count").read_text(), expected)
        self.write("Applications.A", "def a : Nat := 8\n")
        result = self.check(fresh=False)
        self.assertNotEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertEqual((self.root / "audit-count").read_text(), "2")
        self.assertNotIn("PASS: all", result.stdout)

    def test_clean_build_is_reused_and_modified_audit_still_runs(self):
        self.write("Applications.A", '''import Lean
def a : Nat := 7
run_cmd do
  let p : System.FilePath := "compile-count"
  let n ← if ← p.pathExists then IO.FS.readFile p else pure "0"
  IO.FS.writeFile p (toString (n.toNat! + 1))
''')
        self.write("Applications.B", "import Applications.A\nexample : a = 7 := rfl\n")
        dependency = (self.root / ".lake/packages").resolve()
        sibling = self.root / ".lake/retained-input"
        sibling.write_text("keep")
        for args, count in (((), "1"), (("--clean",), "2"), ((), "2")):
            result = self.check(*args, fresh=False)
            self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
            self.assertEqual((self.root / "compile-count").read_text(), count)
            self.assertEqual((self.root / ".lake/packages").resolve(), dependency)
            self.assertTrue((self.root / ".lake/packages").is_dir())
            self.assertEqual(sibling.read_text(), "keep")
        self.write("ProofAudit", "import SquareApplications\n#check changedAuditMustFail\n")
        result = self.check(fresh=False)
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("changedAuditMustFail", result.stdout + result.stderr)
        self.assertEqual((self.root / "compile-count").read_text(), "2")
        self.assertNotIn("PASS: all", result.stdout)

    def test_clean_refuses_symlinked_output_roots_without_touching_target(self):
        for name in (".lake", ".lake/build"):
            with self.subTest(path=name), tempfile.TemporaryDirectory() as other:
                target = Path(other)
                sentinel = target / "verification.json"
                sentinel.write_text("preserve external state")
                path = self.root / name
                if path.exists():
                    shutil.rmtree(path)
                path.symlink_to(target, target_is_directory=True)
                result = self.check("--clean", fresh=False)
                self.assertNotEqual(result.returncode, 0)
                self.assertIn("real .lake", result.stderr)
                self.assertEqual(sentinel.read_text(), "preserve external state")
                path.unlink()
                path.mkdir()

    def test_clean_failures_withhold_candidate_receipt(self):
        self.commit_candidate()
        for module, source in (
            ("ProofAudit", "import SquareApplications\n#check brokenAudit\n"),
            ("Applications.A", "#check brokenCompilation\n"),
        ):
            with self.subTest(module=module):
                result = self.check("--clean", "--candidate", "HEAD", fresh=False)
                self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
                path = module.replace(".", "/") + ".lean"
                original = (self.root / path).read_text()
                self.write(module, source)
                for command in (["git", "add", path], ["git", "commit", "-m", "failing fixture"]):
                    subprocess.run(command, cwd=self.root, check=True, capture_output=True)
                result = self.check("--clean", "--candidate", "HEAD", fresh=False)
                self.assertNotEqual(result.returncode, 0)
                self.assertFalse((self.root / ".lake/verification.json").exists())
                self.assertNotIn("PASS: all", result.stdout)
                self.assertNotEqual(self.check("--verify-candidate", "HEAD", fresh=False).returncode, 0)
                self.write(module, original)
                for command in (["git", "add", path], ["git", "commit", "-m", "repair fixture"]):
                    subprocess.run(command, cwd=self.root, check=True, capture_output=True)

    def test_incremental_repairs_old_output_with_current_trace(self):
        result = self.check(fresh=False)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        output = self.root / ".lake/build/lib/lean/Applications/A.olean"
        sidecar = output.with_name(output.name + ".hash")
        old_output, old_hash = output.read_bytes(), sidecar.read_bytes()
        self.write("Applications.A", "def a : Nat := 1\ndef newValue : Nat := 42\n")
        result = self.check(fresh=False)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        output.write_bytes(old_output)
        sidecar.write_bytes(old_hash)
        self.write("Applications.B", "import Applications.A\n#check newValue\nexample : newValue = 42 := rfl\n")
        result = self.check(fresh=False)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn("Integrity guard: rebuilding Applications.A", result.stdout)
        repaired = output.stat().st_mtime_ns
        result = self.check(fresh=False)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertEqual(output.stat().st_mtime_ns, repaired)
        self.assertNotIn("Integrity guard: rebuilding", result.stdout)

    def test_integrity_rebuilds_missing_and_unrecognized_evidence(self):
        result = self.check(fresh=False)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        trace = self.root / ".lake/build/lib/lean/Applications/A.trace"
        output = trace.with_suffix(".olean")
        for corruption in ("missing-trace", "malformed", "future-schema", "missing-output"):
            with self.subTest(corruption=corruption):
                if corruption == "missing-trace":
                    trace.unlink()
                elif corruption == "malformed":
                    trace.write_text("{")
                elif corruption == "future-schema":
                    data = json.loads(trace.read_text())
                    data["schemaVersion"] = "unknown"
                    trace.write_text(json.dumps(data))
                else:
                    output.unlink()
                result = self.check(fresh=False)
                self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
                self.assertIn("Integrity guard: rebuilding Applications.A", result.stdout)

    def test_integrity_hashes_module_parts_and_recovers_missing_sidecars(self):
        self.write("Applications.A", "module\npublic def a : Nat := 1\n")
        result = self.check(fresh=False)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        base = self.root / ".lake/build/lib/lean/Applications/A"
        for extension in ("olean.private", "ir", "ilean"):
            with self.subTest(extension=extension):
                Path(str(base) + "." + extension).write_bytes(b"corrupt")
                result = self.check(fresh=False)
                self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
                self.assertIn("Integrity guard: rebuilding Applications.A", result.stdout)
        output = Path(str(base) + ".olean")
        unchanged = output.stat().st_mtime_ns
        Path(str(output) + ".hash").unlink()
        result = self.check(fresh=False)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertEqual(output.stat().st_mtime_ns, unchanged)

    def test_integrity_recovery_does_not_restore_artifact_cache(self):
        self.write("Applications.A", '''import Lean
run_cmd do
  let path : System.FilePath := "compile-count"
  let previous ← if ← path.pathExists then IO.FS.readFile path else pure "0"
  IO.FS.writeFile path (toString (previous.toNat! + 1))
def a : Nat := 1
''')
        env = os.environ.copy()
        env.pop("LEAN_PATH", None)
        env["LAKE_ARTIFACT_CACHE"] = "true"
        env["LAKE_RESTORE_ARTIFACTS"] = "true"
        env["LAKE_CACHE_DIR"] = str(self.root / "artifact-cache")
        result = subprocess.run(["lake", "build", "+Applications.A"], cwd=self.root,
                                env=env, capture_output=True, text=True, timeout=45)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertEqual((self.root / "compile-count").read_text(), "1")
        (self.root / ".lake/build/lib/lean/Applications/A.trace").unlink()
        result = subprocess.run(["./check.sh"], cwd=self.root, env=env,
                                capture_output=True, text=True, timeout=45)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertEqual((self.root / "compile-count").read_text(), "2")

        result = subprocess.run(["./check.sh", "--clean"], cwd=self.root, env=env,
                                capture_output=True, text=True, timeout=45)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertEqual((self.root / "compile-count").read_text(), "3")

    def test_integrity_rejects_outputs_changed_during_build_before_audit(self):
        self.write("SquareApplications", '''import Applications.A
import Applications.B
import Lean
run_cmd IO.FS.writeFile ".lake/build/lib/lean/Applications/A.olean" "corrupt"
''')
        result = self.check(fresh=False)
        self.assertNotEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn("Integrity guard rejected build outputs", result.stderr)
        self.assertFalse((self.root / "audit-ran").exists())
        self.assertNotIn("PASS: all", result.stdout)

    def test_independent_compilation_overlaps_and_audit_waits(self):
        for name, other in (("A", "B"), ("B", "A")):
            self.write("Applications." + name, f'''import Lean
run_cmd do
  IO.FS.writeFile "{name}-started" "yes"
  let mut ready := false
  for _ in [:200] do
    if ← System.FilePath.pathExists "{other}-started" then
      ready := true
      break
    IO.sleep 25
  unless ready do throwError "independent compilation did not overlap"
  IO.FS.writeFile "{name}-done" "yes"
''')
        self.write("SquareApplications", '''import Applications.A
import Applications.B
run_cmd do
  unless (← System.FilePath.pathExists "A-done") && (← System.FilePath.pathExists "B-done") do
    throwError "dependent compiled before imports completed"
  IO.FS.writeFile "entrypoint-done" "yes"
''')
        self.write("ProofAudit", '''import SquareApplications
run_cmd do
  unless ← System.FilePath.pathExists "entrypoint-done" do
    throwError "audit ran before entrypoint completed"
  IO.FS.writeFile "audit-ran" "yes"
''')
        result = self.check("--jobs", "2")
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertTrue((self.root / "audit-ran").exists())


    def test_serial_runs_recompile_unchanged_sources_and_ignore_stale_artifacts(self):
        source = self.root / "Applications/A.lean"
        for target in (self.root / "Applications/A.olean",
                       self.root / ".lake/build/lib/lean/Applications/A.olean"):
            target.parent.mkdir(parents=True, exist_ok=True)
            subprocess.run(["lean", "-o", str(target), str(source)], cwd=self.root,
                           check=True, capture_output=True, text=True)
        stale = (self.root / "Applications/A.olean").read_bytes()
        self.write("Applications.A", '''import Lean
 def a : Nat := 7
run_cmd do
  let path : System.FilePath := "compilation-count"
  let previous ← if ← path.pathExists then IO.FS.readFile path else pure "0"
  let count := previous.toNat!
  IO.FS.writeFile path (toString (count + 1))
''')
        self.write("Applications.B", "import Applications.A\nexample : a = 7 := rfl\n")
        for expected in ("1", "2"):
            result = self.check("--jobs", "1")
            self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
            self.assertEqual((self.root / "compilation-count").read_text(), expected)
        self.assertEqual((self.root / "Applications/A.olean").read_bytes(), stale)
        self.assertFalse((self.root / "Applications/B.olean").exists())
        self.assertFalse(list((self.root / ".lake").glob("fresh-check-*")))

    def test_failed_import_blocks_dependents_and_audit(self):
        self.write("Applications.A", "#check missingFixtureDeclaration\n")
        self.write("Applications.B", '''import Applications.A
import Lean
run_cmd IO.FS.writeFile "dependent-ran" "yes"
''')
        result = self.check("--jobs", "2")
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("Applications.A", result.stdout + result.stderr)
        self.assertFalse((self.root / "dependent-ran").exists())
        self.assertFalse((self.root / "audit-ran").exists())
        self.assertFalse(list((self.root / ".lake").glob("fresh-check-*")))

    def test_omitted_source_is_rejected_before_compilation(self):
        self.write("Applications.Omitted", "def omitted : Nat := 0\n")
        for fresh in (False, True):
            with self.subTest(fresh=fresh):
                result = self.check(fresh=fresh)
                self.assertNotEqual(result.returncode, 0)
                self.assertIn("Applications.Omitted", result.stderr)
                self.assertFalse((self.root / "audit-ran").exists())

    def test_missing_import_and_invalid_header_are_early_failures(self):
        for source, diagnostic in (
            ("import Applications.Missing\n", "Applications.Missing"),
            ("public import Applications.A\n", "without `module`"),
        ):
            with self.subTest(source=source):
                self.write("SquareApplications", source)
                result = self.check()
                self.assertNotEqual(result.returncode, 0, result.stdout + result.stderr)
                self.assertIn(diagnostic, result.stdout + result.stderr)
                self.assertNotIn("Rechecking", result.stdout)
                self.assertFalse((self.root / "audit-ran").exists())

    def test_audit_failure_is_not_reported_as_success(self):
        self.write("ProofAudit", "import SquareApplications\n#check missingAuditDeclaration\n")
        for fresh in (False, True):
            with self.subTest(fresh=fresh):
                result = self.check(fresh=fresh)
                self.assertNotEqual(result.returncode, 0)
                self.assertIn("missingAuditDeclaration", result.stdout + result.stderr)
                self.assertNotIn("PASS: all", result.stdout)

    def test_source_guard_rejects_admission(self):
        self.write("Applications.A", "theorem admitted : False := by sorry\n")
        for fresh in (False, True):
            with self.subTest(fresh=fresh):
                result = self.check(fresh=fresh)
                self.assertNotEqual(result.returncode, 0)
                self.assertIn("Forbidden source construct", result.stderr)
                self.assertFalse((self.root / "audit-ran").exists())

    def test_compiler_version_must_match_pin(self):
        (self.root / "lean-toolchain").write_text("leanprover/lean4:v0.0.0\n")
        # An explicit executable avoids elan trying to install the fake pin.
        env = os.environ.copy()
        env["LEAN"] = subprocess.check_output(["elan", "which", "lean"], text=True).strip()
        result = subprocess.run(["./check.sh", "--fresh"], cwd=self.root, env=env,
                                capture_output=True, text=True, timeout=15)
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("Expected leanprover/lean4:v0.0.0", result.stderr)

    def test_invalid_concurrency_is_rejected(self):
        for value in ("0", "-1", "many"):
            result = self.check("--jobs", value)
            self.assertNotEqual(result.returncode, 0)
            self.assertIn("positive integer", result.stderr)

    def test_clean_rejects_conflicting_modes_and_overrides(self):
        for args in (("--clean", "--fresh"), ("--clean", "--jobs", "1"),
                     ("--clean", "--verify-candidate", "HEAD")):
            result = self.check(*args, fresh=False)
            self.assertNotEqual(result.returncode, 0)
            self.assertFalse((self.root / "audit-ran").exists())
        env = {**os.environ, "LEAN": "/not-a-compiler"}
        result = subprocess.run(["./check.sh", "--clean"], cwd=self.root, env=env,
                                capture_output=True, text=True, timeout=15)
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("LEAN override requires --fresh", result.stderr)

    def test_generated_admission_fails_during_compilation(self):
        # This elaborator produces an admission without a forbidden source token.
        self.write("Applications.A", '''import Lean
open Lean Elab Term
elab "unfinishedProof" : term => return (← Lean.Meta.mkSorry (mkConst ``True) false)
theorem generated : True := unfinishedProof
''')
        for args, fresh in (((), True), ((), False), (("--clean",), False)):
            with self.subTest(args=args, fresh=fresh):
                result = self.check(*args, fresh=fresh)
                self.assertNotEqual(result.returncode, 0, result.stdout + result.stderr)
                self.assertIn("declaration uses", result.stdout + result.stderr)
                self.assertFalse((self.root / "audit-ran").exists())
        result = subprocess.run(["lake", "--no-cache", "build", "+Applications.A"],
                                cwd=self.root, capture_output=True, text=True, timeout=45)
        self.assertNotEqual(result.returncode, 0, result.stdout + result.stderr)

    def test_suppressed_admission_warning_still_fails_real_audit(self):
        self.write("ProofAudit", (ROOT / "ProofAudit.lean").read_text())
        self.write("Applications.A", """import Lean
open Lean Elab Term
elab "unfinishedProof" : term => return (← Lean.Meta.mkSorry (mkConst ``True) false)
run_cmd Lean.Elab.Command.modifyScope fun s =>
  { s with opts := s.opts.setBool (Lean.Name.str `warn "sorry") false }
theorem generated : True := unfinishedProof
""")
        for fresh in (True, False):
            with self.subTest(fresh=fresh):
                result = self.check(fresh=fresh)
                self.assertNotEqual(result.returncode, 0, result.stdout + result.stderr)
                self.assertIn("sorryAx", result.stdout + result.stderr)

    def test_ordinary_warning_remains_nonfatal(self):
        self.write("Applications.A", 'import Lean\nrun_cmd Lean.logWarning "ordinary diagnostic"\ndef a := 1\n')
        for fresh in (True, False):
            result = self.check(fresh=fresh)
            self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
            self.assertIn("ordinary diagnostic", result.stdout + result.stderr)


if __name__ == "__main__":
    unittest.main()
