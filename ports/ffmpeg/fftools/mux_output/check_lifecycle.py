"""Compare output initialization, SDP publication and empty-output behavior with pinned ffmpeg."""
import argparse
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from native_fixture import compare_fixture


def check_cli(stock, candidate):
    common = ["-nostdin", "-nostats", "-hide_banner", "-y", "-v", "warning",
              "-bitexact", "-f", "s16le", "-ar", "8000", "-ac", "1", "-i", "in.raw"]
    wave = ["-c:a", "pcm_s16le", "out.wav"]
    rtp = ["-c:a", "pcm_s16be", "-f", "rtp", "-rtpflags", "skip_rtcp", "-ssrc", "123", "-seq", "10"]
    cases = [
        ("stdout-sdp", [*rtp, "media.rtp"], 0, b"m=audio"),
        ("mixed-sdp", ["-sdp_file", "out.sdp", "-map", "0:a", *rtp, "first.rtp",
                       "-map", "0:a", *wave, "-map", "0:a", *rtp, "second.rtp"], 0, b"streamid=1"),
        ("no-rtp", ["-sdp_file", "out.sdp", *wave], 1, b"No output streams in the SDP."),
        ("sdp-open", ["-sdp_file", "absent/out.sdp", *rtp, "media.rtp"], 1, b"Failed to open sdp file"),
        ("empty-warning", ["-frames:a", "0", *wave], 0, b"Output file is empty"),
        ("empty-file", ["-abort_on", "empty_output", "-frames:a", "0", *wave], 1, b"Output file is empty"),
        ("empty-stream", ["-abort_on", "empty_output_stream", "-frames:a", "0", *wave], 1, b"Empty output stream"),
        ("missing-header", ["-c:a", "pcm_s16le", "-f", "mp3", "out.mp3"], 1, b"Nothing was written"),
        ("bitstream-refusal", ["-c:a", "copy", "-bsf:a", "h264_mp4toannexb", "out.wav"], 1,
         b"Error initializing bitstream filter"),
        ("encoder-clock-bsf", ["-enc_time_base", "1/3000", "-bsf:a", "null", *wave], 0, b"WAVE"),
    ]
    rows = []
    with tempfile.TemporaryDirectory(prefix="mux-lifecycle-") as temp:
        for name, args, failure, witness in cases:
            observations = []
            for mode, exe in [("stock", stock), ("checked", candidate)]:
                work = Path(temp) / name / mode
                work.mkdir(parents=True)
                # RTP chooses its initial timestamp randomly. Keep one PCM
                # packet and compare everything except those four bytes.
                (work / "in.raw").write_bytes(bytes(range(256)))
                cmd = subprocess.run([exe, *common, *args], cwd=work, capture_output=True)
                log = re.sub(rb"0x[0-9A-Fa-f]+", b"ADDR", cmd.stderr)
                outputs = {}
                for path in work.iterdir():
                    if path.name == "in.raw":
                        continue
                    data = path.read_bytes()
                    if path.suffix == ".rtp" and data:
                        assert len(data) == 12 + 256 and data[8:12] == bytes([0, 0, 0, 123])
                        data = data[:4] + bytes(4) + data[8:]
                    outputs[path.name] = data
                observations.append((cmd.returncode, cmd.stdout, log, outputs))
            a, b = observations
            if a != b or bool(a[0]) != bool(failure) or witness not in b"".join([a[1], a[2], *a[3].values()]):
                raise ValueError((name, a, b))
            rows.append({"case": name, "exit": a[0], "outputs": {k: len(v) for k, v in a[3].items()}})
    return rows


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock_build", type=Path)
    parser.add_argument("candidate_build", type=Path)
    options = parser.parse_args()
    stock, candidate = options.stock_build.resolve(), options.candidate_build.resolve()
    reports = check_cli(stock / "ffmpeg", candidate / "ffmpeg")
    raw = compare_fixture(stock, candidate, "ffmpeg_mux", HERE / "lifecycle_fixture.c")
    print(json.dumps({"command": reports, "native": raw.decode().splitlines()}, indent=2))
