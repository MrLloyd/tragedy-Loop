"""从仓库根目录运行 python -B lean/audit/joint/test_launcher_time.py。"""
import hashlib
import json
from pathlib import Path
import runpy
import subprocess
import tempfile
import unittest
from unittest.mock import patch


class LauncherTimeTest(unittest.TestCase):
    def test_no_time_limit(self):
        launcher = Path(__file__).resolve().parents[2] / "Protagonist/run_protagonist.py"
        run = runpy.run_path(str(launcher))["run"]
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            exe = root / ".lake/build/bin/protagonist.exe"
            receipt = root / "audit/joint/release.json"
            exe.parent.mkdir(parents=True)
            receipt.parent.mkdir(parents=True)
            exe.write_bytes(b"fixture")
            receipt.write_text(json.dumps({
                "启用": True,
                "protagonist.exe": hashlib.sha256(exe.read_bytes()).hexdigest(),
            }), encoding="utf-8")
            with patch.object(subprocess, "run", return_value=subprocess.CompletedProcess([exe], 0)) as launch:
                self.assertEqual(run(root), 0)
                launch.assert_called_once()
                self.assertEqual(launch.call_args.args[0], [exe])
                self.assertIsNone(launch.call_args.kwargs.get("timeout"))


if __name__ == "__main__":
    unittest.main()
