"""Compare registered AVBSF packet, side-data, header and failure transcripts."""
import argparse
import filecmp
import json
from pathlib import Path
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent


def build_client(build, out, cc, link=None):
    flags = [cc, "-std=c17", "-I", build, "-I", (build / "src").resolve(),
             HERE / "client.c", build / "libavcodec/libavcodec.a"]
    if link:
        flags.append(link / "libvive_h26x_metadata.a")
    flags += [build / "libavutil/libavutil.a", "-lm", "-pthread"]
    if sys.platform == "darwin":
        flags += ["-framework", "CoreFoundation", "-framework", "CoreMedia",
                  "-framework", "CoreVideo"]
    subprocess.run([*flags, "-o", out], check=True)
    return out


def parameter_sets(codec, path):
    keep = {"h264": {7, 8}, "hevc": {32, 33, 34}, "vvc": {12, 13, 14, 15, 16, 17}}[codec]
    header = bytearray()
    for unit in re.split(b"\x00\x00\x00?\x01", path.read_bytes())[1:]:
        kind = unit[0] & 31 if codec == "h264" else (
            (unit[0] >> 1) & 63 if codec == "hevc" else unit[1] >> 3)
        if kind in keep:
            header.extend(b"\x00\x00\x00\x01" + unit)
        elif (codec == "h264" and kind in (1, 5) or
              codec == "hevc" and kind < 32 or codec == "vvc" and kind < 11):
            break
    if not header:
        raise ValueError(f"no parameter sets before first slice in {path}")
    return header


def verify(args):
    out = args.out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    clients = [build_client(args.stock, out / "stock-client", args.cc),
               build_client(args.checked, out / "checked-client", args.cc, args.link)]
    streams = {"h264": args.h264, "hevc": args.hevc, "vvc": args.vvc}
    headers = {}
    for codec, stream in streams.items():
        headers[codec] = out / (codec + ".header")
        headers[codec].write_bytes(parameter_sets(codec, stream))
    malformed = out / "malformed.es"
    malformed.write_bytes(b"\x00\x00\x01\xff")
    results = {}

    def compare(label, codec, spec, mode="plain", expected="ok", file=None, header=None):
        traces = []
        summaries = []
        for name, client in zip(("stock", "checked"), clients):
            trace = out / f"{label}-{name}.trace"
            run = subprocess.run([client, codec, spec, file or streams[codec], mode,
                                  header or "-", trace], capture_output=True, text=True)
            if run.returncode:
                raise RuntimeError((label, name, run.returncode, run.stderr))
            summaries.append(json.loads(run.stdout))
            traces.append(trace)
        if summaries[0] != summaries[1] or not filecmp.cmp(*traces, shallow=False):
            raise AssertionError((label, summaries, traces))
        row = summaries[0]
        if expected == "ok":
            assert row["init"] == 0 and row["input"] > 0, (label, row)
            assert row["output"] == row["input"] + 1 and row["refused"] == 0, (label, row)
        elif expected == "refused":
            assert row["init"] == 0 and row["refused"] > 0, (label, row)
        elif expected == "init":
            assert row["init"] < 0 and row["output"] == 0, (label, row)
        if header and expected == "ok":
            assert row["new_extradata"] > 0, (label, row)
        results[label] = dict(spec=spec, mode=mode, bytes=traces[0].stat().st_size, **row)

    for codec in streams:
        name = codec + "_metadata"
        for option in ("pass", "insert", "remove"):
            compare(f"{codec}-aud-{option}", codec, f"{name}=aud={option}")
        compare(codec + "-header", codec, name + "=aud=insert", header=headers[codec])
        compare(codec + "-alloc", codec, name + "=aud=insert", "alloc-refuse", "refused")
        compare(codec + "-malformed", codec, name, "single", "refused", malformed)
        compare(codec + "-bad-option", codec, name + "=aud=99", expected="init")

    for codec in ("h264", "hevc"):
        name = codec + "_metadata="
        for option, value in {
            "sar-table": "sample_aspect_ratio=12/11", "sar-extended": "sample_aspect_ratio=157/97",
            "colour": "colour_primaries=0:transfer_characteristics=0:matrix_coefficients=3",
            "format-range": "video_format=4:video_full_range_flag=1", "chroma": "chroma_sample_loc_type=3",
            "timing": "tick_rate=60000/1001", "crop": "crop_left=2:crop_right=4:crop_top=2:crop_bottom=2",
            "guess-level": "level=auto", "explicit-level": "level=4.1",
        }.items():
            compare(codec + "-" + option, codec, name + value, header=headers[codec])
        compare(codec + "-odd-crop", codec, name + "crop_left=1", expected="refused")

    for label, options in {
        "vui": "overscan_appropriate_flag=1:fixed_frame_rate_flag=0:zero_new_constraint_set_flags=1",
        "one-b": "level=1b",
        "uuid": "sei_user_data=01234567-89ab-cdef-0123-456789ABCDEF+Vive",
    }.items():
        compare("h264-" + label, "h264", "h264_metadata=" + options)
    compare("h264-fixed-timing-refusal", "h264", "h264_metadata=fixed_frame_rate_flag=1", expected="refused")
    compare("h264-bad-uuid", "h264", "h264_metadata=sei_user_data=1234+bad", expected="init")
    compare("h264-uuid-long", "h264",
            "h264_metadata=sei_user_data=" + ("-" * 33) + "ab" * 16 + "+long", expected="init")
    compare("h264-high-one-b", "h264", "h264_metadata=level=1b:aud=insert",
            file=HERE.parents[1] / "results/h264-idct/streams/high.h264")
    compare("h264-field-crop", "h264", "h264_metadata=crop_top=2:crop_bottom=4",
            file=HERE.parents[1] / "h264_entropy/fixtures/yuv422p10le-field.h264")
    compare("h264-filler-pass", "h264", "h264_metadata", "filler")
    compare("h264-filler-remove", "h264", "h264_metadata=delete_filler=1", "filler")
    orientation = "h264_metadata=display_orientation="
    for mode in ("plain", "matrix", "bad-matrix"):
        compare("h264-orientation-" + mode, "h264", orientation + "insert:rotate=-37:flip=horizontal", mode)
    for mode in ("extract", "remove", "insert"):
        compare("h264-sei-" + mode, "h264",
                orientation + "insert:rotate=90:flip=vertical," + orientation + mode)
        assert results["h264-sei-" + mode]["matrices"] > 0
    for ticks in (0, 3):
        compare(f"hevc-poc-{ticks}", "hevc", f"hevc_metadata=tick_rate=48:num_ticks_poc_diff_one={ticks}")
    compare("hevc-dimensions", "hevc", "hevc_metadata=width=256:height=64:crop_right=2:crop_top=4")
    compare("hevc-conflict", "hevc", "hevc_metadata=width=8:crop_left=0:crop_right=0", expected="refused")
    compare("hevc-oversize", "hevc", "hevc_metadata=height=16000", expected="refused")
    compare("hevc-hrd-auto", "hevc", "hevc_metadata=level=auto", file=args.hevc_hrd)
    compare("hevc-tiles-auto", "hevc", "hevc_metadata=level=auto", file=args.hevc_tiles)
    compare("vvc-missing-picture", "vvc", "vvc_metadata=aud=insert", "single", "refused", headers["vvc"])
    compare("vvc-separate-header", "vvc", "vvc_metadata=aud=insert", file=args.vvc_ph)
    compare("vvc-replace", "vvc", "vvc_metadata=aud=remove,vvc_metadata=aud=insert")
    return results


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for key in ("stock", "checked", "link", "out", "hevc", "hevc-hrd", "hevc-tiles", "vvc", "vvc-ph"):
        parser.add_argument("--" + key, type=Path, required=True)
    parser.add_argument("--h264", type=Path, default=HERE.parents[1] / "results/h264-idct/streams/baseline.h264")
    parser.add_argument("--cc", default="clang")
    args = parser.parse_args()
    report = verify(args)
    (args.out / "results.json").write_text(json.dumps(report, indent=2) + "\n")
    print(f"{len(report)} paired AVBSF transcripts matched")
