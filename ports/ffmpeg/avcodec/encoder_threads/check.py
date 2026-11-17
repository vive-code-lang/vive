"""Compare worker admission, ordered output, callback errors and initialization failures."""
import argparse
import difflib
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parents[1]))
from upstream.api_client import build_test_client

if __name__ == "__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("stock",type=Path)
    p.add_argument("vive",type=Path)
    a=p.parse_args()
    with tempfile.TemporaryDirectory() as directory:
        for driver in ("check.c","policy_check.c"):
            rows=[]
            for b in (a.stock,a.vive):
                exe=build_test_client(b.resolve(), HERE/driver, Path(directory)/"check")
                rows.append(subprocess.check_output([exe],text=True).splitlines())
            if rows[0]!=rows[1]:
                raise ValueError("\n".join(difflib.unified_diff(*rows,"stock","Surface")))
            print(f"{len(rows[0])} {driver} observations matched")
