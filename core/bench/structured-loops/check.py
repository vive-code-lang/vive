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
    units = []
    for name in ("observe", "progress"):
        unit = work/(name+".c")
        unit.write_bytes(subprocess.check_output([core/".lake/build/bin/nativeC","export",source,name,"vive_"+name]))
        units.append(unit)
    flags = ["-fsanitize=address,undefined","-fno-sanitize-recover=all"] if args.sanitize else []
    exe = work/"observe"
    subprocess.run([os.getenv("CC","cc"),"-std=c11","-O3",*flags,"-I",core/"runtime",here/"host.c",*units,"-o",exe],check=True)
    subprocess.run([exe],input=frames,check=True)
    subprocess.run([exe,"finish"],stdout=subprocess.DEVNULL,check=True)
    try:
        subprocess.run([exe,"stall"],stdout=subprocess.PIPE,check=True,timeout=0.5)
    except subprocess.TimeoutExpired as stop:
        assert stop.stdout == b"entered\n"
    else:
        raise AssertionError("native code returned from a stalled Core loop")
