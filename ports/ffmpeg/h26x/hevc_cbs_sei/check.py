"""Check all eleven registered HEVC CBS SEI handlers against FFmpeg 8.1.1."""
import argparse
import os
from pathlib import Path
import shlex
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
PORT = HERE.parents[1]
sys.path[:0] = [str(PORT), str(PORT / "upstream")]
from h26x.hevc_cbs_sei.build import ROOTS
from h26x.cbs.check import remux
from qoi_upstream_check import link_line


def probe(build, dest, cc, extra=(), headers=()):
    obj = dest.with_suffix(".o")
    subprocess.run([cc, "-O2", "-std=c11", "-DHAVE_AV_CONFIG_H", *headers, "-I", build, "-I", build / "src",
                    "-I", build / "src/libavcodec",
                    "-c", HERE / "probe.c", "-o", obj], check=True)
    cmd = [a for a in link_line(build) if not a.endswith(".o")]
    cmd[1:1] = [obj, *extra]
    cmd[cmd.index("-o") + 1] = dest
    subprocess.run(cmd, cwd=build, check=True)
    return dest


def compare(a, b, context):
    if a != b:
        at = next((i for i, (x, y) in enumerate(zip(a, b)) if x != y), min(len(a), len(b)))
        raise ValueError(f"{context} differs at {at}: {a[max(0,at-50):at+65]!r} vs {b[max(0,at-50):at+65]!r}")


def check(stock, checked, samples, cc):
    for build, expected in ((stock, set()), (checked, {"vive_" + n for n in ROOTS})):
        symbols = subprocess.check_output(["nm", "-u", build / "libavcodec/cbs_h265.o"], text=True)
        actual = {s.lstrip("_") for s in symbols.split() if s.lstrip("_").startswith("vive_hsei_")}
        if actual != expected:
            raise ValueError(f"{build} imported {sorted(actual)}, expected {sorted(expected)}")
    with tempfile.TemporaryDirectory() as temp:
        tmp = Path(temp)
        clients = [probe(b, tmp / name, cc) for b, name in ((stock, "stock"), (checked, "checked"))]
        rows = [subprocess.check_output([exe]) for exe in clients]
        displays = b"PAYLOAD 176 variant 0\n"
        compare(*(row.partition(displays)[0] for row in rows), "timing and metadata payloads")
        if rows[0].count(b"PAYLOAD ") != 88:
            raise ValueError("payload descriptor coverage changed")
        # Preserve independent expectations from the native reader/writer at
        # the boundary where the original accepted a 601st decoding unit.
        src = (stock / "src").resolve()
        unit = Path("libavcodec/cbs_h265.c")
        template = unit.with_name("cbs_h265_syntax_template.c")
        (tmp / unit.parent).mkdir()
        for file in (unit, template, unit.with_suffix(".h")):
            (tmp / file).write_bytes((src / file).read_bytes())
        subprocess.run(["git", "apply", HERE / "native-timing-count.patch", HERE / "native-display-width.patch"],
                       cwd=tmp, check=True,
                       env=os.environ | {"GIT_CEILING_DIRECTORIES": str(tmp.parent)})
        correct = tmp / "cbs_h265.o"
        subprocess.run([cc, "-std=c11", "-O2", "-DHAVE_AV_CONFIG_H", "-I", stock, "-I", src,
                        "-I", src / "libavcodec", "-c", tmp / unit, "-o", correct], check=True)
        control = probe(stock, tmp / "corrected", cc, (correct,), ("-I", tmp))
        compare(rows[1], subprocess.check_output([control]), "all corrected payloads")
        print(f"11 types, 88 cases, {len(rows[1])} state, cursor, trace and output bytes match corrected native")
        for last in ("599", "600"):
            a, b, c = [subprocess.check_output([exe, last]) for exe in [*clients, control]]
            compare(b, c, "decoding unit bound")
            if last == "599":
                compare(a, c, "600 legal decoding units")
                if b"LIMIT read:0:" not in b or b"LIMIT write:0:" not in b:
                    raise ValueError("valid maximum number of decoding units failed to round trip")
            elif a == c or b"LIMIT write:-1094995529:" not in c or b"LIMIT read:-1094995529:" not in c:
                raise ValueError("the excess decoding unit was not refused")
        print("600 decoding units round trip; 601 refused on read and write against corrected native")
        public = [subprocess.check_output([exe, "public"]) for exe in (*clients, control)]
        compare(public[0], public[1], "public NAL round trips")
        compare(public[1], public[2], "corrected public NAL round trips")
        if public[0].count(b"PUBLIC ") != 11:
            raise ValueError("a public NAL round trip is missing")
        print("all 11 prefix/suffix payloads round trip through ff_cbs_read and ff_cbs_write_fragment_data")
        original, wide, native = [subprocess.check_output([exe, "wide"]) for exe in (*clients, control)]
        compare(wide, native, "wide display dimensions")
        if (b"DISPLAY 16 d4 roundtrip=0" not in original or
                b"DISPLAY f16 8135c3d4 roundtrip=1" not in wide):
            raise ValueError("the 12- and 32-bit display mantissas did not round trip")
        print("12- and 32-bit display mantissas round trip in both corrected readers")
        stream = samples / "hevc-conformance/HRD_A_Fujitsu_2.bit"
        base, _ = remux(stock / "ffmpeg", "hevc", stream, None)
        rendered = [remux(b / "ffmpeg", "hevc", stream, "hevc_metadata=aud=insert:sample_aspect_ratio=4/3")[0]
                    for b in (stock, checked)]
        compare(*rendered, "registered metadata writer")
        if not rendered[0] or rendered[0] == base:
            raise ValueError("the registered writer did not change the input")
        traces = [remux(b / "ffmpeg", "hevc", stream, "trace_headers", trace=True) for b in (stock, checked)]
        compare(*traces, "registered trace_headers filter")
        if not any(b"Buffering Period" in line or b"Picture Timing" in line for line in traces[0][1]):
            raise ValueError("the conformance stream did not exercise timing payloads")
        print(f"HRD: {len(rendered[0])} changed stream bytes and {len(traces[0][1])} trace lines match")
        name = "hevc-conformance-HRD_A_Fujitsu_2"
        for path, b in zip(clients, (stock, checked)):
            root = tmp / ("fate-" + path.name)
            reports = root / "tests/data/fate"
            reports.mkdir(parents=True)
            run = shlex.join(["framecrc", "-flags", "output_corrupt", "-i", str(stream)])
            subprocess.run([src / "tests/fate-run.sh", "fate-" + name, samples, "", b, run], cwd=root, check=True)
            if (reports / (name + ".rep")).read_text().split(":")[:2] != [name, "0"]:
                raise ValueError("incomplete upstream FATE report")
        print("HRD_A_Fujitsu_2 decoded FATE reference matched in both builds")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    for name in ("stock", "checked", "samples"):
        p.add_argument(name, type=Path)
    p.add_argument("--cc", default=os.environ.get("CC", "cc"))
    a = p.parse_args()
    check(a.stock.resolve(), a.checked.resolve(), a.samples.resolve(), a.cc)
