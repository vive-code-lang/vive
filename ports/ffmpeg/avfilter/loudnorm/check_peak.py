"""Compare the checked limiter's attack and release with the pinned FFmpeg source."""
import argparse
from pathlib import Path
import shutil
import subprocess
import tempfile

from upstream.api_client import build_test_client

HERE = Path(__file__).resolve().parent


def check(stock, core, generated=None):
    with tempfile.TemporaryDirectory() as directory:
        work = Path(directory)
        worker = work / "vive_loudnorm_peak.c"
        if generated:
            shutil.copyfile(generated, worker)
        else:
            source = HERE / "peak.vive"
            subprocess.run([core/".lake/build/bin/nativeC", "export-many", source, work,
                            "loudnorm_peak", "vive_loudnorm_peak", "--trust-foreign-module", source], check=True)
        for h in (core / "runtime").glob("*.h"):
            (work / h.name).symlink_to(h.resolve())
        (work / "peak_check.c").symlink_to(HERE / "peak_check.c")
        test = work / "limiter.c"
        test.write_text('#include "peak_check.c"\n#include "vive_loudnorm_peak.c"\n')
        subprocess.run([build_test_client(stock.resolve(), test, work/"limiter")], check=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path, help="configured stock FFmpeg build directory")
    parser.add_argument("--core", type=Path, default=HERE.parents[3]/"core")
    parser.add_argument("--generated", type=Path, help="reuse an exported C worker on a different CPU")
    args = parser.parse_args()
    check(args.stock, args.core.resolve(), args.generated)
