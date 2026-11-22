"""An edit that reuses Core admission must still move native breakpoints."""
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

CORE = Path(__file__).resolve().parents[3]


def main():
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp).resolve()
        project = work / "sample"
        shutil.copytree(CORE / "tests/integration/packages/mixed", project)
        source = project / "reader.vive"
        library = work / ("test.dylib" if sys.platform == "darwin" else "test.so")
        command = [sys.executable, CORE / "tools/packages/build.py", "build", project,
                   "--cache", work / "cache", "--debug", "--kind", "shared", "-o", library]
        original = source.read_text()
        for gap in (0, 3):
            source.write_text("\n" * gap + original)
            subprocess.run(command, check=True, stdout=subprocess.DEVNULL)
            listing = subprocess.check_output([
                "lldb", "--no-lldbinit", "--batch", "-o", f"breakpoint set -f reader.vive -l {2 + gap}",
                "-o", "breakpoint list -v", library,
            ], text=True)
            assert "packet_read" in listing and f"{source}:{2 + gap}" in listing, listing
        print("Package breakpoint followed the edited implementation through a cached rebuild")


if __name__ == "__main__":
    main()
