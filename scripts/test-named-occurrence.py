"""Run after lake build Examples.NamedOccurrence in the project shell."""
import subprocess
import unittest


class Occurrence(unittest.TestCase):
    def invoke(self, source):
        p = subprocess.run(
            ["lake", "env", "lean", "--run", "scripts/NamedOccurrence.lean", *source.split()],
            text=True, capture_output=True, check=False,
        )
        self.assertEqual(p.returncode, 0, p.stdout + p.stderr)
        return p.stdout

    def check_proof(self, proof, *, altered=False):
        p = subprocess.run(
            ["lake", "env", "lean", "-EhasSorry", "--stdin"],
            input=proof, text=True, capture_output=True, check=False,
        )
        if altered:
            self.assertNotEqual(p.returncode, 0)
        else:
            self.assertEqual(p.returncode, 0, p.stdout + p.stderr)

    def test_occurrence_at_duplicate_value(self):
        proof = self.invoke("input q 7,8,7 at 0 let q rotate q return q")
        self.assertIn("[8, 7, 7]", proof)
        self.assertEqual(proof.count("Status.live 2"), 2)
        self.check_proof(proof)
        self.check_proof(proof.replace("Status.live 2", "Status.live 1", 1), altered=True)


if __name__ == "__main__":
    unittest.main()
