"""Compare queue state, fractional timestamps, diagnostics and denied growth with stock."""
import argparse
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from upstream.registered_client import link_client


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--stock", required=True, type=Path)
    p.add_argument("--checked", required=True, type=Path)
    p.add_argument("--work", required=True, type=Path)
    p.add_argument("--object", type=Path, help="use a separately compiled registered object over the checked build")
    p.add_argument("--archive", type=Path, help="checked archive accompanying --object")
    a = p.parse_args()
    a.work.mkdir(parents=True, exist_ok=True)
    traces = []
    for mode, build in (("stock", a.stock), ("checked", a.checked)):
        obs = [a.object.resolve()] if mode == "checked" and a.object else []
        libs = [a.archive.resolve()] if mode == "checked" and a.archive else []
        exe = link_client(build.resolve(), HERE / "check.c", (a.work / mode).resolve(), obs, libs)
        result = subprocess.run([exe], capture_output=True, check=True)
        traces.append((result.stdout, result.stderr))
    if traces[0] != traces[1]:
        for mode, (data, log) in zip(("stock", "checked"), traces):
            (a.work / (mode + ".trace")).write_bytes(data + log)
        raise SystemExit(f"audio frame queue differs; transcripts in {a.work}")
    print(traces[0][1].decode().strip())


if __name__ == "__main__":
    main()
