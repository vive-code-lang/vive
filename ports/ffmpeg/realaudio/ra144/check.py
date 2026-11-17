"""Exercise the registered RealAudio 1.0 codec on upstream speech recordings."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import re
import subprocess

FATE = ("ra3-144", "ra-144", "acodec-ra144")
RECORDINGS = ("realaudio/ra3.ra", "real/ra3_in_rm_file.rm")

def checks(build, samples):
    subprocess.run(["make", "SAMPLES=" + str(samples), *("fate-" + t for t in FATE)], cwd=build, check=True)
    results = {t: (build/"tests/data/fate"/(t + ".rep")).read_text().strip() for t in FATE}
    for target, receipt in results.items():
        if receipt.split(":")[:2] != [target, "0"]:
            raise ValueError((target, receipt))
    return results

def ffmpeg(build, options, data=None):
    p = subprocess.run([build/"ffmpeg", "-nostdin", "-nostats", "-v", "error", *options],
                       input=data, capture_output=True, check=True)
    return p.stdout, re.sub(rb" @ 0x[0-9a-fA-F]+", b"", p.stderr)

def same(builds, options, data=None):
    with ThreadPoolExecutor() as pool:
        a, b = pool.map(lambda build: ffmpeg(build, options, data), builds)
    if a != b:
        offset = next((i for i, (x, y) in enumerate(zip(a[0], b[0])) if x != y), None)
        raise ValueError((options, "first difference", offset, "bytes", len(a[0]), len(b[0]), a[1], b[1]))
    return a[0]

def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--stock", type=Path, required=True)
    p.add_argument("--candidate", type=Path, required=True)
    p.add_argument("--samples", type=Path, required=True)
    p.add_argument("--out", type=Path, required=True)
    a = p.parse_args()
    builds = [a.stock.resolve(), a.candidate.resolve()]
    samples = a.samples.resolve()
    a.out.mkdir(parents=True, exist_ok=True)
    with ThreadPoolExecutor() as pool:
        control, candidate = pool.map(lambda b: checks(b, samples), builds)
    rows = []
    for name in RECORDINGS:
        pcm = same(builds, ["-i", samples/name, "-vn", "-f", "s16le", "pipe:1"])
        encoded = same(builds, ["-f", "s16le", "-ar", "8000", "-ac", "1", "-i", "pipe:0",
                                "-map_metadata", "-1", "-fflags", "+bitexact", "-c:a", "real_144",
                                "-f", "rm", "pipe:1"], pcm)
        replay = same(builds, ["-f", "rm", "-i", "pipe:0", "-f", "s16le", "pipe:1"], encoded)
        if not pcm or not replay:
            raise ValueError(name)
        rows.append(dict(source=name, pcm_bytes=len(pcm), encoded_rm_bytes=len(encoded),
                         roundtrip_pcm_bytes=len(replay)))
    (a.out/"result.json").write_text(json.dumps(dict(stock_fate=control, candidate_fate=candidate,
                                                      recordings=rows), indent=2) + "\n")
    print(rows)

if __name__ == "__main__":
    main()
