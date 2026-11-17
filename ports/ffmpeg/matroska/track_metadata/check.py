"""Read subtitle and mapping tracks through FFmpeg's registered Matroska demuxer."""
import argparse
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from matroska.tracks.check import element, movie, observe, track, uint, video


def mapping(kind, value, data=b""):
    fields = uint(0x41e7, kind) + uint(0x41f0, value) + element(0x41a4, b"mapping")
    return element(0x41e4, fields + element(0x41ed, data))


def grade(stock, checked, work, samples):
    work.mkdir(parents=True, exist_ok=True)
    fixtures = []
    for kind, value in ((0, 1), (0, 7), (1, 1), (4, 4), (4, 1), (2, 1), (15, 3),
                        (0x64766343, 2), (0x64767643, 4)):
        for tail in (b"", bytes.fromhex("01000dfd01630000")):
            wire = movie([track(1, 1, b"V_MPEGH/ISO/HEVC", video() + mapping(kind, value, tail))])
            name = f"map-{kind:x}-{value}-{len(tail)}"
            target = work / (name + ".mkv")
            target.write_bytes(wire)
            fixtures.append((name, target, True))
    for role, extra in ((b"D_WEBVTT/CAPTIONS", b""), (b"D_WEBVTT/DESCRIPTIONS", b""),
                        (b"D_WEBVTT/METADATA", b""), (b"S_ARIBSUB", b"\x30\x00\x08"),
                        (b"S_ARIBSUB", b"\x87\x00\x12"), (b"S_ARIBSUB", b"\x80\x00\x12")):
        name = (role.decode().split("/")[-1] + extra.hex())
        target = work / (name + ".mkv")
        target.write_bytes(movie([track(1, 17, role, private=extra)]))
        fixtures.append((name, target, False))
    if samples:
        fixtures.extend((p, samples / p, False) for p in ("dovi-p7-hvce.mkv", "hdr10_plus_vp9_sample.webm", "subtitle_zlib.mks"))
    result = {}
    for name, path, has_map in fixtures:
        for strict in ((False, True) if has_map else (False,)):
            flags = ["-strict", "strict"] if strict else []
            for mode, src, data in (("file", path, None), ("pipe", "pipe:0", path.read_bytes())):
                args = ["-loglevel", "warning", *flags, "-f", "matroska", "-fflags", "+noparse+nofillin",
                        "-show_streams", "-of", "json", src]
                expected, actual = (observe(arm / "ffprobe", args, data) for arm in (stock, checked))
                assert expected == actual, (name, strict, mode, expected, actual)
                rc, content, errors = actual
                streams = json.loads(content).get("streams", [])
                if name == "dovi-p7-hvce.mkv":
                    assert any(sd.get("side_data_type") == "DOVI configuration record" for st in streams for sd in st.get("side_data_list", [])), streams
                if has_map and name.startswith("map-4-1-"):
                    assert (rc != 0) == strict and b"Invalid Block Addition Value" in errors
                result[f"{name}-{mode}-{int(strict)}"] = [rc, len(streams)]
    return {"comparisons": len(result), "status_and_streams": result}


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    for key in ("stock", "checked", "work", "report"):
        cli.add_argument("--" + key, type=Path, required=True)
    cli.add_argument("--samples", type=Path)
    args = cli.parse_args()
    result = grade(args.stock, args.checked, args.work, args.samples)
    args.report.write_text(json.dumps(result, indent=2) + "\n")
    print(result["comparisons"], "registered Matroska metadata reads")
