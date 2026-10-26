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
VIVE = {"decoders": [*CODECS, "adpcm_ima_wav", "flac", "pcm_s24be", "qtrle", "png"], "encoders": [*CODECS, "pcm_s24be", "flac"],
        "demuxers": ["wav", "yuv4mpegpipe", "flac"], "muxers": ["wav", "yuv4mpegpipe", "flac"], "filters": ["volume"]}
SUBSTITUTED = {"decoders": VIVE["decoders"], "encoders": VIVE["encoders"],
               "demuxers": ["yuv4mpegpipe"], "muxers": ["yuv4mpegpipe"], "filters": ["volume"]}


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
              "partial_components": {
                  "h264": "Checked NAL extraction in Annex B and length-prefixed streams. The 8-bit little-endian 4x4 full and DC-only inverse transform slots use Vive. Entropy decoding, prediction, grouped transforms and output frames remain upstream.",
                  "hevc": "Checked NAL extraction in Annex B and length-prefixed streams. Picture reconstruction and output frames remain upstream.",
                  "qtrle": "The RGB24 decoder checks the selected row commands before writing and preserves the previous frame across deltas and duplicates. Other color depths and the encoder remain upstream.",
                  "png,apng": "Standalone static RGB8/RGBA8 PNG uses checked chunk/CRC parsing, filter and pass reconstruction, and RGBA expansion with zlib inflation. The registered upstream PNG/APNG decoder uses checked scanlines; upstream handles its chunks, animation and color expansion."},
              "scope": "Names in the upstream source registry, including optional and platform-specific components. A listed Vive profile covers only the cases in the acceptance suite. Counts do not measure implementation effort or feature parity."}
    output = json.dumps(report, indent=2) + "\n"
    if args.out: args.out.write_text(output)
    else: print(output, end="")


if __name__ == "__main__":
    main()
