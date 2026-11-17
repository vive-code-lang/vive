"""Compare the DSP entry and its Musepack, QDM2 and MP3 consumers with stock."""
import argparse
from itertools import zip_longest
import json
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent


def compare(stock, checked, samples, work, probes=None):
    work.mkdir(exist_ok=True, parents=True)
    if probes is None:
        sys.path.insert(0, str(HERE.parents[3]))
        from ports.ffmpeg.upstream.registered_client import link_client
    paths = []
    for i, (build, label) in enumerate(((stock, "stock"), (checked, "checked"))):
        probe = probes[i] if probes else link_client(build, HERE / "check.c", work / (label + "-probe"))
        path = work / (label + ".rows")
        with path.open("wb") as out:
            subprocess.run([probe], stdout=out, check=True)
        paths.append(path)
    results = {"direct_calls": 0, "overlap_cases": 0, "unused_fixed_lanes": 0,
               "direct_mismatches": 0, "first_mismatch": None, "decodes": []}
    with paths[0].open() as ref, paths[1].open() as got:
        for left, right in zip_longest(ref, got):
            if left:
                key = left.split()[0]
                results[{"overlap": "overlap_cases", "unused": "unused_fixed_lanes"}.get(key, "direct_calls")] += 1
            if left != right:
                results["direct_mismatches"] += 1
                if results["first_mismatch"] is None:
                    results["first_mismatch"] = [left and left.rstrip(), right and right.rstrip()]

    for name, codec, fmt in [
        ("musepack/inside-mp7.mpc", "mpc7", "s16le"),
        ("musepack/inside-mp8.mpc", "mpc8", "s16le"),
        ("qdm2/subpacket12.mov", "qdm2", "s16le"),
        ("qt-surge-suite/surge-2-16-B-QDM2.mov", "qdm2", "s16le"),
        ("mp3-conformance/compl.bit", "mp3", "s16le"),
        ("mp3-conformance/compl.bit", "mp3float", "f32le"),
    ]:
        for dispatch in ("default", "scalar"):
            cpu = [] if dispatch == "default" else ["-cpuflags", "0"]
            demux = ["-f", "mp3"] if name.endswith(".bit") else []
            args = ["-nostdin", "-v", "error", *cpu, "-c:a", codec, *demux,
                    "-i", samples / name, "-map", "0:a:0", "-f", fmt, "-"]
            a, b = (subprocess.run([build / "ffmpeg", *args], capture_output=True)
                    for build in (stock, checked))
            results["decodes"].append({"input": name, "decoder": codec, "dispatch": dispatch,
                                       "stock_exit": a.returncode, "checked_exit": b.returncode,
                                       "bytes": len(a.stdout), "equal": a.stdout == b.stdout})
    (work / "summary.json").write_text(json.dumps(results, indent=2) + "\n")
    return (results["direct_calls"] > 0 and results["direct_mismatches"] == 0 and
            all(r["equal"] and r["bytes"] and r["stock_exit"] == r["checked_exit"] == 0
                for r in results["decodes"]))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for arg in ("stock", "checked", "samples", "work"):
        parser.add_argument("--" + arg, type=Path, required=True)
    parser.add_argument("--probes", nargs=2, type=Path,
                        help="stock and checked probes already linked to their respective builds")
    args = parser.parse_args()
    sys.exit(not compare(args.stock.resolve(), args.checked.resolve(), args.samples.resolve(),
                         args.work.resolve(), [p.resolve() for p in args.probes] if args.probes else None))
