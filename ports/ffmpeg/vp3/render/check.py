"""Compare pictures, draw-band offsets, grayscale and frame-threaded decoding."""
import argparse
import json
from pathlib import Path
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from upstream.avclient import client_link
from upstream.video_decoder_check import Tape, client, compare


def public_parser(build, exe):
    link = client_link(build)
    i = link.index("ffprobe_g")
    link[i:i + 1] = [exe, "-std=c11", "-I", build, "-I", (build / "src").resolve(), HERE.parent / "parser_check.c"]
    subprocess.run(link, cwd=build, check=True)
    subprocess.run([exe], check=True)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    for name in ("stock", "vive", "samples", "work"):
        p.add_argument("--" + name, type=Path, required=True)
    a = p.parse_args()
    w = a.work.resolve()
    w.mkdir(exist_ok=True, parents=True)
    pair = [client(d.resolve(), w / name, options=HERE / "client_options.h") for d, name in [(a.stock, "stock"), (a.vive, "checked")]]
    for build, name in [(a.stock, "stock"), (a.vive, "checked")]:
        public_parser(build.resolve(), w / (name + "-parser"))
    records = []
    for file in ("vp3/vp31.avi", "vp3/offset_test.ogv", "vp3/coeff_level64.mkv", "vp4/KTkvw8dg1J8.avi"):
        tag = subprocess.check_output([a.stock.resolve() / "ffprobe", "-v", "error", "-select_streams", "v:0",
                                       "-show_entries", "stream=codec_tag", "-of", "csv=p=0",
                                       a.samples / file], text=True).strip()
        short = Path(file).stem
        full = w / (short + ".tape")
        subprocess.run([pair[0], "dump", a.samples / file, full], check=True, capture_output=True)
        n = len(Tape.read(full).packets)
        for name, options in (("bands", {"VIVE_VP3_BANDS": "1"}),
                              ("gray", {"VIVE_VP3_BANDS": "1", "VIVE_VP3_GRAY": "1"}),
                              ("threaded", {"VIVE_VIDEO_THREADS": "4"})):
            label = short + "-" + name
            result = compare(label, pair, full, w, count=n, VIVE_VIDEO_TAG=tag, **options)
            trace = (w / (label + ".checked.log")).read_bytes()
            result["bands"] = len(re.findall(rb"(?m)^BAND ", trace))
            if "VIVE_VP3_BANDS" in options and not result["bands"]:
                raise ValueError(f"{label}: no draw_horiz_band event")
            if name == "threaded" and b"THREADS active=1 workers=4" not in trace:
                raise ValueError(f"{label}: frame threading was inactive")
            records.append(result)
    (w / "report.json").write_text(json.dumps(records, indent=2) + "\n")
    print(json.dumps({k: sum(r[k] for r in records) for k in ("frames", "bands", "bytes")}))


if __name__ == "__main__":
    main()
