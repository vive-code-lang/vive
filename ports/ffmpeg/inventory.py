"""Compare the checked Vive port to the components registered by the pinned FFmpeg."""

import argparse
import json
from pathlib import Path
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from reference import CACHE, REVISION


FAMILIES = ["decoders", "encoders", "demuxers", "muxers", "filters", "parsers", "bsfs", "protocols", "indevs", "outdevs"]
CODECS = ["pcm_alaw", "pcm_mulaw", "qoi"]
VIVE = {"decoders": [*CODECS, "adpcm_ima_wav", "flac"], "encoders": CODECS,
        "demuxers": ["wav", "yuv4mpegpipe", "flac"], "muxers": ["wav", "yuv4mpegpipe"]}
SUBSTITUTED = {"decoders": [*CODECS, "adpcm_ima_wav"], "encoders": CODECS,
               "demuxers": ["yuv4mpegpipe"], "muxers": ["yuv4mpegpipe"]}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--upstream", type=Path, default=CACHE / ("FFmpeg-" + REVISION))
    parser.add_argument("--out", type=Path)
    args = parser.parse_args()
    configure = args.upstream.resolve() / "configure"
    rows = []
    for family in FAMILIES:
        names = set(subprocess.check_output([configure, "--list-" + family], text=True).split())
        implemented = VIVE.get(family, [])
        if not set(implemented) <= names:
            raise SystemExit(f"{family}: port entry missing in upstream configure")
        rows.append({"family": family, "upstream_registered": len(names),
                     "vive_profiles": implemented, "inside_upstream_ffmpeg": SUBSTITUTED.get(family, [])})
    report = {"upstream": REVISION, "rows": rows,
              "scope": "Names in the upstream source registry, including optional and platform-specific components. A listed Vive profile covers only the cases in the acceptance suite. Counts do not measure implementation effort or feature parity."}
    output = json.dumps(report, indent=2) + "\n"
    if args.out: args.out.write_text(output)
    else: print(output, end="")


if __name__ == "__main__":
    main()
