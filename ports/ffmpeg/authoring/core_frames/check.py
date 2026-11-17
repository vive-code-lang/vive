# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Exercise a linked archived SGI family and a deliberately changed pixel step."""
import argparse
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[3] / "core"


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--lake", default="lake")
    args = p.parse_args()
    source = CORE.parent / "benchmarks/studies/ffmpeg/reservation_products/images/sgi/source"
    with tempfile.TemporaryDirectory() as tmp:
        project = Path(tmp).resolve()
        (project / "core").mkdir()
        (project / "core/std").symlink_to(CORE / "std", target_is_directory=True)
        module = Path("ports/ffmpeg/sgi_images")
        shutil.copytree(source / module, project / module)
        inputs = sorted((project / module).glob("*.vive"))
        output = project / "surface"
        subprocess.run([sys.executable, HERE / "frames.py", "--lake", args.lake,
                        "--out", output, *inputs], check=True)
        packed = output / "pack.vive"
        text = packed.read_text()
        packed.write_text(text.replace("plane *% unit", "plane +% unit", 1))
        result = subprocess.run([args.lake, "env", "lean", "--run", HERE / "SourceWords.lean",
                                 "check", project / module / packed.name, packed],
                                cwd=CORE, capture_output=True, text=True)
        if not result.returncode or "changed checked SSA" not in result.stdout + result.stderr:
            raise ValueError("the changed SGI channel offset did not produce an SSA difference")
        print(f"{len(inputs)} linked SGI modules matched, and the changed channel offset was detected")


if __name__ == "__main__":
    main()
