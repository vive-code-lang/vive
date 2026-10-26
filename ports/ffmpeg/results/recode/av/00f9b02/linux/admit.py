"""Gate the retained measured fixtures and their physical stdout durations."""
import argparse
from datetime import datetime, timezone
import json
import os
from pathlib import Path
import struct
import subprocess
import sys

MEDIA_GATE = Path(__file__).resolve().parents[2] / "b9d23b1/linux/admit.py"


def utc():
    return datetime.now(timezone.utc).isoformat()


def elements(data, start, end):
    def vint(pos, identifier):
        width = 9 - data[pos].bit_length()
        value = int.from_bytes(data[pos:pos + width], "big")
        return (value if identifier else value - (1 << (7 * width))), width
    while start < end:
        tag, width = vint(start, True)
        size, size_width = vint(start + width, False)
        body = start + width + size_width
        yield tag, start, body, min(end, body + size)
        start = body + size


def physical_info(path):
    with path.open("rb") as file:
        data = file.read(65536)
    _, _, a, b = next(row for row in elements(data, 0, len(data)) if row[0] == 0x18538067)
    _, start, a, b = next(row for row in elements(data, a, b) if row[0] == 0x1549A966)
    info_hex = data[start:b].hex()
    fields = {tag: (pos, body, end) for tag, pos, body, end in elements(data, a, b)}
    _, scale_start, scale_end = fields[0x2AD7B1]
    duration_start, value_start, value_end = fields[0x4489]
    raw = data[value_start:value_end]
    return {"segment_info_hex": info_hex, "segment_info_offset": start,
            "tick_ns": int.from_bytes(data[scale_start:scale_end], "big"),
            "duration_ticks": struct.unpack({4: ">f", 8: ">d"}[len(raw)], raw)[0],
            "duration_element_hex": data[duration_start:value_end].hex(),
            "output_bytes": path.stat().st_size}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("stock", "candidate", "output", "admission", "fixtures", "reference"):
        parser.add_argument("--" + name, type=Path, required=True)
    parser.add_argument("--revision", required=True)
    parser.add_argument("--trace", action="store_true")
    args = parser.parse_args()
    args.output.mkdir(parents=True, exist_ok=False)
    (args.output / "admission.json").write_bytes(args.admission.read_bytes())
    env = {k: v for k, v in os.environ.items() if not k.startswith(("VIVE_", "ASAN_", "UBSAN_"))}
    report = {"candidate_revision": args.revision, "candidate": str(args.candidate.resolve()),
              "stock": str(args.stock.resolve()), "started_utc": utc(),
              "transport": "nonseekable stdout redirected to a regular capture file", "workloads": {}}
    journal = (args.output / "duration-commands.jsonl").open("w", buffering=1)

    def run(argv):
        started = utc()
        result = subprocess.run([os.fspath(x) for x in argv], stdin=subprocess.DEVNULL,
                                stdout=subprocess.PIPE, stderr=subprocess.PIPE, env=env)
        journal.write(json.dumps({"argv": [os.fspath(x) for x in argv], "cwd": str(Path.cwd()),
                                 "started_utc": started, "finished_utc": utc(),
                                 "returncode": result.returncode}) + "\n")
        if result.returncode:
            raise RuntimeError((argv, result.returncode, result.stderr.decode(errors="replace")))
        return result

    argv = [sys.executable, MEDIA_GATE, "--stock", args.stock,
            "--candidate", args.candidate, "--revision", args.revision,
            "--fixtures", args.fixtures, "--reference", args.reference, "--output", args.output / "media"]
    if args.trace:
        argv.append("--trace")
    result = run(argv)
    (args.output / "media-gate.stdout").write_bytes(result.stdout)
    (args.output / "media-gate.stderr").write_bytes(result.stderr)
    for case in ("short", "medium", "large"):
        observations = {}
        for arm, path in (("stock", args.fixtures / (case + "-stock.mkv")),
                          ("candidate", args.output / "media" / (case + "-candidate.mkv"))):
            physical = physical_info(path)
            (args.output / (case + "-" + arm + "-segment-info.hex")).write_text(physical["segment_info_hex"] + "\n")
            probe = run([args.stock.with_name("ffprobe"), "-v", "error", "-show_entries",
                         "format=duration:format_tags=DURATION:stream=index:stream_tags=DURATION",
                         "-of", "json", path])
            (args.output / (case + "-" + arm + "-ffprobe.json")).write_bytes(probe.stdout)
            (args.output / (case + "-" + arm + "-ffprobe.stderr")).write_bytes(probe.stderr)
            observations[arm] = {"path": str(path), **physical,
                                 "format_duration": json.loads(probe.stdout)["format"].get("duration")}
        for field in ("tick_ns", "duration_ticks", "duration_element_hex", "format_duration"):
            assert observations["candidate"][field] == observations["stock"][field], (case, field, observations)
        report["workloads"][case] = {"passed": True, **observations}
        print(case, "media and duration passed", flush=True)
    report.update(passed=True, finished_utc=utc())
    (args.output / "gate.json").write_text(json.dumps(report, indent=2) + "\n")
    journal.close()


if __name__ == "__main__":
    main()
