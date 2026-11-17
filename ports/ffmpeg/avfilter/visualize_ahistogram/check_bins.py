"""Compare histogram edge cases against a configured stock FFmpeg build."""
import argparse
from pathlib import Path
import subprocess
import tempfile

from upstream.api_client import build_test_client

HERE = Path(__file__).resolve().parent


def check(stock, core, generated):
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        unit = work / "vive_ahist_bin.c"
        if generated:
            unit.symlink_to(generated.resolve())
        else:
            source = HERE / "histogram.vive"
            subprocess.run([core/".lake/build/bin/nativeC","export-many",source,work,"ahist_bin","vive_ahist_bin",
                            "--trust-foreign-module",source,"--trust-foreign-module",core/"std/ambient_f32.vive"],check=True)
        for header in (core/"runtime").glob("*.h"):
            (work/header.name).symlink_to(header.resolve())
        (work/"bin_check.c").symlink_to(HERE/"bin_check.c")
        driver = work/"driver.c"
        driver.write_text('#include "bin_check.c"\n#include "vive_ahist_bin.c"\n')
        subprocess.run([build_test_client(stock.resolve(), driver, work/"bins")],check=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path, help="configured stock FFmpeg build directory")
    parser.add_argument("--core", type=Path, default=HERE.parents[3]/"core")
    parser.add_argument("--generated", type=Path, help="reuse an exported bin worker")
    args = parser.parse_args()
    check(args.stock, args.core.resolve(), args.generated)
