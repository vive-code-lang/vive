"""Compare registered EBML reads while probing complete and incomplete Matroska files."""
import argparse
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from matroska.check import element, vint
from matroska.lacing.check import movie, observe


def inputs():
    sample = movie(3, 0, b"\x10\x20" * 8)
    tag = bytes.fromhex("18538067")
    offset = sample.index(tag)
    prefix, segment = sample[:offset], sample[offset + len(tag):]
    width = 9 - segment[0].bit_length()
    body = segment[width:]
    for length_width in range(1, 9):
        # The Void length uses the chosen width even though its payload is small.
        padded = b"\xec" + vint(3, length_width) + b"pad"
        yield f"void-width-{length_width}", prefix + element(0x18538067, padded + body), True
    yield "zero-element-id", prefix + element(0x18538067, b"\0" + body), False
    yield "zero-size-marker", prefix + tag + b"\0", False
    for id_width in range(5, 9):
        yield f"overlong-id-{id_width}", prefix + element(0x18538067, vint(1, id_width) + b"\x80"), False
    for n in range(8):
        yield f"short-segment-size-{n}", prefix + tag + vint(64, 8)[:n], False


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--stock", required=True, type=Path)
    cli.add_argument("--checked", required=True, type=Path)
    cli.add_argument("--report", type=Path)
    args = cli.parse_args()
    records = {}
    for name, source, complete in inputs():
        cmd = ["-f", "matroska", "-i", "pipe:0", "-show_packets", "-show_entries", "packet=size,pts", "-of", "json"]
        expected, actual = (observe(arm / "ffprobe", cmd, source) for arm in (args.stock, args.checked))
        assert expected == actual, (name, expected, actual)
        status, output, log = actual
        if complete:
            assert status == 0 and [p["size"] for p in json.loads(output)["packets"]] == ["16"], name
        else:
            assert log, name
        records[name] = status
    result = json.dumps({"cases": len(records), "ffprobe_status": records}, indent=2) + "\n"
    if args.report:
        args.report.write_text(result)
    print(result, end="")


if __name__ == "__main__":
    main()
