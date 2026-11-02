import sys
import unittest

from benchmarks.build import command


class BuildCommandTests(unittest.TestCase):
    def test_failure_reports_the_tool_diagnostic_and_build_summary(self):
        script = (
            "import sys\n"
            "sys.stdout.write('native linker diagnostic')\n"
            "print('build failed', file=sys.stderr)\n"
            "sys.exit(1)\n"
        )
        with self.assertRaises(RuntimeError) as raised:
            command([sys.executable, "-I", "-S", "-c", script])

        lines = str(raised.exception).splitlines()
        self.assertIn("native linker diagnostic", lines)
        self.assertIn("build failed", lines)
