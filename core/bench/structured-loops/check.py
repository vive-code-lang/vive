"""Compare native loop entries, writeback, refusals and faults with full Core frames."""
import argparse
import os
import subprocess
import tempfile
from pathlib import Path

here = Path(__file__).resolve().parent
core = here.parents[1]
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--sanitize", action="store_true")
args = parser.parse_args()
with tempfile.TemporaryDirectory() as folder:
    work = Path(folder)
    source = here / "rounds.vive"
    frames = subprocess.check_output(["lake","env","lean","--run",here/"Reference.lean",source],cwd=core)
    unit = work/"observe.c"
    unit.write_bytes(subprocess.check_output([core/".lake/build/bin/nativeC","export",source,"observe","vive_observe"]))
    flags = ["-fsanitize=address,undefined","-fno-sanitize-recover=all"] if args.sanitize else []
    exe = work/"observe"
    subprocess.run([os.getenv("CC","cc"),"-std=c11","-O3",*flags,"-I",core/"runtime",here/"host.c",unit,"-o",exe],check=True)
    subprocess.run([exe],input=frames,check=True)
