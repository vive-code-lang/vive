"""Compare Snow's first-pass report and second-pass packets through file and pipe I/O."""
import json
from pathlib import Path
import re
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
from me_wavelet.check import pictures


def two_pass(ffmpeg, directory, raw, input_file, rate, pipe):
    directory.mkdir(parents=True, exist_ok=True)
    prefix = directory / "stats"
    for stage in (1, 2):
        destination = directory / f"pass-{stage}.nut"
        command = [ffmpeg, "-nostdin", "-v", "error", "-y", "-f", "rawvideo",
                   "-pixel_format", "yuv420p", "-video_size", "80x48", "-framerate", "25",
                   "-i", "pipe:0" if pipe else input_file, "-threads", "1", "-c:v", "snow",
                   "-strict", "-2", "-b:v", rate, "-g", "4", "-pass", str(stage),
                   "-passlogfile", prefix, "-fflags", "+bitexact", "-f", "nut",
                   "pipe:1" if pipe else destination]
        with (directory / f"pass-{stage}.stderr").open("wb") as errors:
            result = subprocess.run(command, input=raw if pipe else None,
                                    stdout=subprocess.PIPE if pipe else subprocess.DEVNULL,
                                    stderr=errors)
        if result.returncode:
            detail = (directory / f"pass-{stage}.stderr").read_text(errors="replace")
            raise RuntimeError(f"{ffmpeg} pass {stage} at {rate} exited {result.returncode}: {detail}")
        if pipe:
            destination.write_bytes(result.stdout)
    return (directory / "stats-0.log").read_bytes(), destination


def check_two_pass(stock, candidate, work):
    """Use build directories containing ffmpeg. Stock ffprobe reads the checked packets."""
    work.mkdir(parents=True, exist_ok=True)
    count = 12
    raw = pictures(80, 48, count)
    source = work / "input.yuv"
    source.write_bytes(raw)
    for rate in ("250k", "60k"):
        reports = []
        packets = []
        for transport in ("file", "pipe"):
            pair = [two_pass(build / "ffmpeg", work / rate / transport / label,
                             raw, source, rate, transport == "pipe")
                    for label, build in (("stock", stock), ("vive", candidate))]
            (expected_report, expected_file), (report, media) = pair
            if report != expected_report:
                raise ValueError(f"{rate} {transport} Snow first-pass reports differ")
            sequence = re.findall(rb"^in:(\d+) out:(\d+) type:(\d+) ", report, re.MULTILINE)
            indices = [(int(i), int(o)) for i, o, _ in sequence]
            if indices != [(i, i) for i in range(count)] or {t for _, _, t in sequence} != {b"1", b"2"}:
                raise ValueError(f"{rate} {transport} Snow first-pass I/P frame sequence differs")
            if media.read_bytes() != expected_file.read_bytes():
                raise ValueError(f"{rate} {transport} Snow second-pass containers differ")
            # NUT can add an index to a seekable file. Compare Snow payload bytes
            # and timing across the transports after inspecting each matched pair.
            values = json.loads(subprocess.check_output([
                stock / "ffprobe", "-v", "error", "-select_streams", "v:0", "-show_packets",
                "-show_entries", "packet=pts,dts,size,flags,data", "-show_data", "-of", "json", media,
            ]))["packets"]
            if len(values) != count or any(not p["data"].strip() or int(p["size"]) <= 0 for p in values):
                raise ValueError(f"{rate} {transport} expected {count} nonempty second-pass packets")
            reports.append(report)
            packets.append(values)
        if reports[0] != reports[1] or packets[0] != packets[1]:
            raise ValueError(f"{rate} Snow file and pipe differ")
        payload = sum(int(packet["size"]) for packet in packets[0])
        print(f"Snow two-pass {rate}: file and pipe matched {count} first-pass rows "
              f"and {count} second-pass packets ({payload} payload bytes per transport)", flush=True)
