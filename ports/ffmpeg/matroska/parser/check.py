"""Compare finite, unbounded and damaged EBML masters on files and streams."""
import argparse
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from matroska.check import element, vint
from matroska.lacing.check import movie, observe


def cases():
    source = movie(3, 0, bytes(range(16)))
    segment = bytes.fromhex("18538067")
    start = source.index(segment)
    prefix = source[:start]
    width = 9 - source[start+4].bit_length()
    body = source[start+4+width:]
    info = bytes.fromhex("1549a966")
    assert body.startswith(info)
    width = 9 - body[4].bit_length()
    after = 4 + width
    end = after + (int.from_bytes(body[4:after], "big") & ((1 << (width*7))-1))
    remaining = body[end:]
    unknown_info = info + b"\xff" + body[after:end]

    def doc(payload, unknown=False):
        return prefix + element(0x18538067, payload, unknown=unknown)

    yield "finite", doc(body), None
    yield "unknown-segment", doc(body, True), None
    yield "unknown-parent-return", doc(unknown_info + remaining, True), b"unknown-length"
    yield "unknown-in-finite", doc(unknown_info + remaining), b"inside parent with finite size"
    yield "unknown-scalar", doc(element(0x1549a966, b"\x2a\xd7\xb1\xff", unknown=True) + remaining, True), b"unknown length"
    yield "unknown-extension", doc(b"\x98\xff"+body, True), b"no syntax"
    yield "wide-time-scale", doc(element(0x1549a966, b"\x2a\xd7\xb1"+vint(9)+bytes(9))+remaining), b"Invalid length"
    yield "crosses-parent", doc(element(0x1549a966, b"\x2a\xd7\xb1"+vint(8)+b"\0")+remaining), b"exceeds"
    yield "padded", doc(element(0xec,b"ignored")*9+body), None
    yield "skipped-extension", doc(element(0x98,b"ignored")*3+body), None
    yield "lost-stream-sync", doc(element(0x98,b"")*24+body, True), None
    yield "short-unknown-skip", prefix + segment + b"\xff\x98"+vint(180)+b"x", None


def grade(stock, checked, work):
    work.mkdir(parents=True, exist_ok=True)
    cases_by_name = {}
    for name, wire, warning in cases():
        path = work / (name + ".mkv")
        path.write_bytes(wire)
        for transport, src, data in (("file", path, None), ("pipe", "pipe:0", wire)):
            query = ["-loglevel", "warning", "-f", "matroska", "-i", src, "-show_packets", "-show_streams", "-show_data", "-of", "json"]
            reference, result = (observe(arm / "ffprobe", query, data) for arm in (stock, checked))
            assert reference == result, (name, transport, reference, result)
            status, output, diagnostics = result
            if warning:
                assert warning in diagnostics, (name, transport, diagnostics)
            if name in ("finite", "unknown-segment", "padded", "skipped-extension", "unknown-parent-return"):
                assert status == 0 and [p["size"] for p in json.loads(output)["packets"]] == ["16"]
            if name == "lost-stream-sync":
                assert (b"considered as invalid data" in diagnostics) == (transport == "pipe")
            cases_by_name[f"{name}-{transport}"] = status
    return {"comparisons": len(cases_by_name), "exit_codes": cases_by_name}


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    for key in ("stock", "checked", "work", "report"):
        cli.add_argument("--" + key, type=Path, required=True)
    args = cli.parse_args()
    result = grade(args.stock, args.checked, args.work)
    args.report.write_text(json.dumps(result, indent=2) + "\n")
    print(result["comparisons"], "matched public finite, unknown and damaged-element reads")
