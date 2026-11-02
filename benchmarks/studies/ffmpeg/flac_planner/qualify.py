#!/usr/bin/env python3
"""Run the recorded FFmpeg and libsndfile validation with the host's SoundFile binding."""
import argparse
import json
from pathlib import Path
import shutil
import sys
import tempfile

import soundfile


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("upstream", type=Path)
    parser.add_argument("actors", type=Path)
    parser.add_argument("folder", type=Path)
    parser.add_argument("cc")
    args = parser.parse_args()
    sys.path.insert(0, str(args.upstream))
    import flac_encode_compare as operator

    programs = {role: args.actors / ("api-" + role) for role in operator.MODES}
    args.folder.mkdir(parents=True, exist_ok=True)
    inputs = operator.fixtures(programs, args.actors / "stock-ffmpeg", args.folder)
    with tempfile.TemporaryDirectory(dir=args.folder) as scratch:
        scratch = Path(scratch)
        for name in ("original", "stereo_intervals"):
            shutil.copy2(args.actors / (name + ".o"), scratch / (name + ".o"))
        capacities = operator.capacity_checks(args.cc, scratch)
    print(json.dumps({"capacity_checks": capacities, "libsndfile": soundfile.__libsndfile_version__,
                      "soundfile": soundfile.__version__,
                      "streams": [{"channels": ch, "block": block, "frames": 8,
                                   "decoded_pcm_bytes": path.stat().st_size,
                                   "encoded_stream_bytes": {role: (args.folder / f"{role}-{ch}-{block}.flac").stat().st_size
                                                            for role in operator.MODES}}
                                  for (ch, block), path in inputs.items()]}))


if __name__ == "__main__":
    main()
