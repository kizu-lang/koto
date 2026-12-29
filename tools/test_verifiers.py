import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest


class CertificateTests(unittest.TestCase):
    def run_cli(self, source, command, *args, expected=0):
        root = Path(__file__).resolve().parents[1]
        target = root / "target"
        target.mkdir(exist_ok=True)
        with tempfile.TemporaryDirectory(dir=target) as folder:
            path = Path(folder) / "test.koto"
            path.write_text(source, encoding="utf-8")
            result = subprocess.run(
                [str(root / "koto"), command, path.name, *args, "--no-cache"],
                cwd=folder, capture_output=True, timeout=30,
            )
            self.assertEqual(result.returncode, expected, result.stderr + result.stdout)
            if expected:
                self.assertIn(b"error", result.stderr + result.stdout)
            if "--cert" in args and not expected:
                return (path.parent / "test.json").read_bytes()
            return result.stdout

    def run_verifier(self, kind, data, expected):
        path = Path(__file__).with_name(f"verify_{kind}.py")
        result = subprocess.run(
            [sys.executable, str(path), "-"], input=data, capture_output=True, timeout=20
        )
        self.assertEqual(result.returncode, expected, result.stderr)
        self.assertNotIn(b"Traceback", result.stderr)

    def test_json(self):
        for kind in ("cic", "num", "cert"):
            with self.subTest(kind=kind):
                self.run_verifier(kind, b"\xff", 1)
                self.run_verifier(kind, b"[" * 1500 + b"]" * 1500, 1)
        self.run_verifier("cert", br'{"spec":"\ud800","datas":{},"enums":{},"declared_theorems":0,"theorems":[]}', 1)
        self.run_verifier("cic", b'{"format":"koto-cic-v1","module":"M","decls":null,"decls":[]}', 1)
        self.run_verifier("cic", b'{"format":"koto-cic-v1","module":"","decls":[]}', 1)

    def test_cic_certificate(self):
        source = (
            "module M\n"
            "inductive Nat : Type { zero : Nat, succ : Nat -> Nat }\n"
            "inductive Eq (A : Type) (x : A) : A -> Prop { refl : Eq A x x }\n"
            "def n : Nat := 400\n"
            "theorem t : Eq Nat n 400 { rfl }\n"
        )
        cert = self.run_cli(source, "check", "--cert", "test.json")
        self.run_verifier("cic", cert, 0)

    def test_cli_arguments(self):
        source = "spec M var x: int init { x == 0 } action step { x' = x }"
        self.run_cli(source, "check", "--cert", "--bad", expected=2)
        self.run_cli(source, "trace", "--seed", str(2**64), expected=2)
        self.run_cli("spec M init { false }", "trace", "--count", "1", expected=1)
        args = ("--count", "1", "--steps", "1", "--itf", "--seed")
        decimal = self.run_cli(source, "trace", *args, str(2**64 - 1))
        self.assertEqual(decimal, self.run_cli(source, "trace", *args, "0xffffffffffffffff"))
        self.assertEqual(len(json.loads(decimal)["states"]), 2)

    def test_deep_proof_graph(self):
        n = 1100
        nodes = [
            {"id": i, "kind": "SimpStep", "goal": "|- true", "detail": "simp", "children": [i + 1]}
            for i in range(n)
        ]
        nodes.append({"id": n, "kind": "Refl", "goal": "|- true"})
        theorem = {"name": "t", "requires": [], "ensures": "true", "root_goal": "|- true", "root": 0, "nodes": nodes}
        doc = {"spec": "M", "datas": {}, "enums": {}, "declared_theorems": 1, "theorems": [theorem]}
        self.run_verifier("cert", json.dumps(doc).encode(), 0)
        nodes[-2]["children"] = [0]
        self.run_verifier("cert", json.dumps(doc).encode(), 1)
        theorem["root"] = n
        self.run_verifier("cert", json.dumps(doc).encode(), 1)
        theorem["nodes"] = [{"id": -1, "kind": "Refl", "goal": "|- true"}]
        theorem["root"] = -1
        self.run_verifier("cert", json.dumps(doc).encode(), 1)

    def test_deep_interval_tree(self):
        n = 1100
        source = f"numeric M theorem t(x in [0,{n + 1}]) ensures x >= 0 {{ interval() }}"
        doc = json.loads(self.run_cli(source, "check", "--cert", "test.json"))
        nodes = [
            {
                "id": i, "kind": "Split", "box": [["0", str(n + 1 - i)]],
                "var": 0, "mid": str(n - i), "left": i + 1, "right": n + 1 + i,
            }
            for i in range(n)
        ]
        nodes.append({"id": n, "kind": "VerifiedLeaf", "box": [["0", "1"]]})
        nodes.extend(
            {"id": n + 1 + i, "kind": "VerifiedLeaf", "box": [[str(n - i), str(n + 1 - i)]]}
            for i in range(n)
        )
        doc["theorems"][0]["nodes"] = nodes
        self.run_verifier("num", json.dumps(doc).encode(), 0)
        nodes[n - 1]["left"] = 0
        self.run_verifier("num", json.dumps(doc).encode(), 1)

    def test_numeric_integer_fields(self):
        source = "numeric M theorem t(x in [1e5000,1e5000]) ensures x > 1 { interval() }"
        cert = self.run_cli(source, "check", "--cert", "test.json")
        self.run_verifier("num", cert, 0)
        doc = json.loads(cert)
        theorem = doc["theorems"][0]
        node = theorem["nodes"][0]
        for invalid in (False, 0.0):
            node["id"] = invalid
            self.run_verifier("num", json.dumps(doc).encode(), 1)
        node["id"] = 0
        theorem["name"] = "\ud800"
        self.run_verifier("num", json.dumps(doc).encode(), 1)
        theorem["name"] = "t"
        node.update(kind="Split", var=0, mid="0", left=0, right=0)
        self.run_verifier("num", json.dumps(doc).encode(), 1)


if __name__ == "__main__":
    unittest.main()
