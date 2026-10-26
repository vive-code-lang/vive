"""Exercise FLAC input across actual raw-audio and WAVE output paths."""

import argparse
import json
from pathlib import Path
import struct
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
from fixtures import CODEC, REFERENCE, VIVE, execute, verify_reference
from reference import REVISION


def with_total(source, total):
    # STREAMINFO stores the 36-bit sample count in the low bits of this field.
    field = int.from_bytes(source[18:26], "big") & ~((1 << 36) - 1)
    return source[:18] + (field | total).to_bytes(8, "big") + source[26:]


def check(reference, vive, directory):
    frame_count = 531
    cases = []
    for channels, rate in ((1, 8000), (2, 48000)):
        pcm = struct.pack(f"<{channels * frame_count}h", *(
            (i * 673 + i * i * 31) % 65536 - 32768 for i in range(channels * frame_count)))
        source = directory / "source.flac"
        execute([reference, "-v", "error", "-y", "-f", "s16le", "-ar", str(rate), "-ac", str(channels),
                 "-i", "pipe:0", "-c:a", "flac", "-frame_size", "128", source], pcm)
        known = source.read_bytes()
        assert int.from_bytes(known[18:26], "big") & ((1 << 36) - 1) == frame_count
        for fmt, codec in CODEC.items():
            for container in (fmt, "wav"):
                output = directory / "stock.dat"
                execute([reference, "-v", "error", "-y", "-i", source, "-map_metadata", "-1", "-bitexact",
                         "-c:a", codec, "-f", container, output])
                expected = output.read_bytes()
                for declared, data in (("known", known), ("unknown", with_total(known, 0))):
                    got = execute([vive, "-f", "flac", "-i", "-", "-c:a", codec, "-f", container, "-"], data)
                    assert got == expected, (channels, declared, codec, container)
                    cases.append([channels, declared, codec, container, len(got)])

        packets = json.loads(execute([reference.with_name("ffprobe"), "-v", "error", "-show_packets",
                                      "-show_entries", "packet=pos,duration", "-of", "json", source]))["packets"]
        # Removing the final whole frame keeps all remaining frame CRCs valid. Only
        # declared total samples distinguish truncation from a shorter unknown-length stream.
        start = int(packets[-1]["pos"])
        rejected = subprocess.run([vive, "-f", "flac", "-i", "-", "-f", "wav", "-"],
                                  input=known[:start], capture_output=True)
        assert rejected.returncode == 1 and not rejected.stdout
        prefix = execute([vive, "-f", "flac", "-i", "-", "-f", "s16le", "-"], with_total(known[:start], 0))
        assert prefix == pcm[:(frame_count - int(packets[-1]["duration"])) * channels * 2]
    return cases


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--reference", type=Path, default=REFERENCE)
    p.add_argument("--vive", type=Path, default=VIVE)
    p.add_argument("--report", type=Path)
    args = p.parse_args()
    reference = args.reference.resolve()
    verify_reference(reference)
    with tempfile.TemporaryDirectory(prefix="vive-flac-cli-") as tmp:
        cases = check(reference, args.vive.resolve(), Path(tmp))
    if args.report:
        args.report.write_text(json.dumps({"ffmpeg_revision": REVISION, "columns": ["channels", "declared_samples",
            "codec", "container", "output_bytes"], "cases": cases, "whole_frame_truncation_channels": [1, 2]}, indent=2) + "\n")
    print(f"FLAC CLI: {len(cases)} exact raw/WAVE outputs and two declared-length truncation checks passed.")
