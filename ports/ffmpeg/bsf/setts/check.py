"""Compare the release and checked registered setts filters through FFmpeg's AVBSF API."""
import argparse
from collections import Counter
import errno
import json
from pathlib import Path
import re
import shlex
import subprocess

HERE = Path(__file__).resolve().parent
VARS = ("N TS POS PREV_INPTS PREV_INDTS PREV_INDURATION PREV_OUTPTS PREV_OUTDTS "
        "PREV_OUTDURATION NEXT_PTS NEXT_DTS NEXT_DURATION PTS DTS DURATION STARTPTS "
        "STARTDTS TB TB_OUT SR NOPTS").split()
RICH = "R S1 S2 R R S2 R S3 R S4 R S5 F R S6 R E R R S5 F R S7 R S8 R S9 R E R R".split()
FAULT = "S3 R S4 !{} R S5 R E R R"
END = -int.from_bytes(b"EOF ", "little")


def clients(build, out, cc, exports, checked):
    make = dict(line.split("=", 1) for line in (build / "ffbuild/config.mak").read_text().splitlines()
                if "=" in line)
    src = (build / "src").resolve()
    include = ["-I", build, "-I", src, "-I", src / "libavcodec", "-I", src / "compat/stdbit"]
    components = ["avcodec"]
    if (build / "libswresample/libswresample.a").is_file():
        components.append("swresample")
    components.append("avutil")
    libs = [build / f"lib{name}/lib{name}.a" for name in components]
    if checked:
        include += ["-I", exports]
    for name in components:
        libs.extend(shlex.split(make.get("EXTRALIBS-" + name, "")))
    tag = "checked" if checked else "stock"
    base = [cc, "-std=c17", *include]
    result = {}
    for faults in (False, True):
        exe = out / (tag + ("-fault" if faults else ""))
        overlay = []
        if faults:
            obj = exe.with_suffix(".o")
            subprocess.run([*base, "-O2", "-Dav_packet_ref=setts_test_packet_ref",
                            "-Dav_packet_alloc=setts_test_packet_alloc",
                            "-Dav_packet_free=setts_test_packet_free", "-c",
                            src / "libavcodec/bsf/setts.c", "-o", obj], check=True)
            overlay.append(obj)
        subprocess.run([*base, HERE / "probe.c", *overlay, "-L", exports, *libs, "-o", exe], check=True)
        result[faults] = exe
    imports = subprocess.check_output(["nm", "-u", build / "libavcodec/bsf/setts.o"], text=True)
    roots = sorted(set(re.findall(r"\b_?(vive_bsf_setts_\w+)", imports)))
    assert roots == (["vive_bsf_setts_config", "vive_bsf_setts_packet", "vive_bsf_setts_prepare"]
                     if checked else [])
    return result, roots


def settings(ts="-", duration="-", pts="-", dts="-", source="1/48000",
             out="-", pre=0, rate=48000, rounding="nearest"):
    return list(map(str, (ts, duration, pts, dts, source, out, pre, rate, rounding)))


def cases():
    yield "default", settings(), RICH, False
    for flag in (0, 1):
        for var in VARS:
            # Make the subsecond variables observable after integer rounding.
            expr = var + "*1e9" if var in ("TB", "TB_OUT") else var
            yield f"{var}-{flag}", settings(ts=expr, source="1001/30000", out="1/1000", pre=flag), RICH, False
    yield "state", settings(ts="st(0,ld(0)+3)", duration="st(0,ld(0)+7)",
                            pts="st(0,ld(0)+11)", dts="st(0,ld(0)+13)"), RICH, False
    yield "override", settings(ts="TS+22", pts="TS-STARTPTS", duration="TS+0.5"), RICH, False
    yield "duration-ts", settings(pts="TS", dts="TS", duration="TS"), RICH, False
    yield "fate-clock", settings(ts="PTS/2",
            duration="if(eq(NEXT_PTS,NOPTS),PREV_OUTDURATION,(NEXT_PTS-PTS)/2)"), RICH, False
    yield "subtitle-duration", settings(pts="PTS", duration="if(gt(DURATION,0),DURATION,"
            "if(eq(PTS,NOPTS),0,if(eq(NEXT_PTS,NOPTS),0,NEXT_PTS-PTS)))"), RICH, False
    yield "override-state", settings(ts="TS+40", pts="st(0,ld(0)+5)", dts="st(0,ld(0)+13)"), (
        "S3 R S4 R P- D- S5 R P+ D+ E R R".split()), False
    yield "eval-order", settings(ts="print(1000+N)", duration="print(2000+N)",
                                 pts="print(3000+N)", dts="print(4000+N)"), RICH, False
    yield "round", settings(pts="if(mod(N,2),-4.5,3.5)", dts="if(mod(N,2),2.5,-1.5)"), RICH, False
    for source, out, pre in (("0/0", "-", 1), ("-1/48000", "-", 0), ("1/48000", "-", 1),
                             ("0/0", "1/90000", 1), ("1/1", "1/2147483647", 1),
                             ("2147483647/1", "1/2147483647", 0), ("1/11", "raw=0/-3", 1)):
        yield f"clock-{source}-{out}-{pre}", settings(pts="TS", dts="TS", duration="(TB+TB_OUT)*1e6",
                                                       source=source, out=out, pre=pre), RICH, False
    for mode in ("nearest", "up", "down", "zero"):
        yield "ambient-" + mode, settings(pts="PTS-NOPTS", dts="2.5", duration="-1.5",
                                          rounding=mode), RICH, False
        for expression in ("0/0", "1/0", "-1/0", "2^63", "-2^63"):
            yield "integer-result-" + mode + "-" + expression, settings(ts=expression, rounding=mode), RICH, False
    for key in ("ts", "duration", "pts", "dts"):
        yield "invalid-" + key, settings(**{key: "bogus("}), [], False
    for rational in ("raw=0/0", "raw=-1/2", "raw=1/0", "raw=1/-2"):
        yield "invalid-" + rational, settings(out=rational), [], False
    yield "empty", settings(), ["R", "E", "R", "R", "F", "R", "E", "R"], False
    for nth in (1, 2, 3):
        yield f"shell-{nth}", settings(), [f"@{nth}"], True
    for nth in (1, 2):
        yield f"refusal-{nth}", settings(pts="N", dts="PTS", duration="PREV_OUTDURATION+1"), FAULT.format(nth).split(), True


def run(exe, args):
    p = subprocess.run([exe, *args], capture_output=True, text=True, check=True)
    # FFmpeg logs the address of each newly allocated parser/BSF context.
    stderr = re.sub(r" @ 0x[0-9a-fA-F]+", " @ <context>", p.stderr)
    return p.stdout, stderr


def compare(args):
    out = args.out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    traces = out / "traces"
    traces.mkdir(exist_ok=True)
    stock, _ = clients(args.stock.resolve(), out, args.cc, args.exports.resolve(), False)
    checked, roots = clients(args.checked.resolve(), out, args.cc, args.exports.resolve(), True)
    totals = Counter()
    for label, opts, ops, faults in cases():
        pristine = run(stock[faults], opts + ops)
        changed = run(checked[faults], opts + ops)
        assert pristine == changed, (label, pristine, changed)
        stdout, stderr = pristine
        lines = [line.split() for line in stdout.splitlines()]
        header = lines[0]
        packets = [line for line in lines if line[0] == "P"]
        held = {int(line[1]): line for line in lines if line[0] == "held"}
        received = [int(line[1]) for line in lines if line[0] == "R"]
        if label.startswith("invalid"):
            assert int(header[1]) < 0 and stderr, (label, header, stderr)
        elif label.startswith("shell"):
            assert int(header[1]) == -errno.ENOMEM
        else:
            assert int(header[1]) == 0
        if ops == RICH:
            assert [int(p[1]) for p in packets] == [1, 2, 3, 4, 6, 7, 8, 9], label
            assert [-errno.EAGAIN, END] == [received[0], received[-1]]
            assert ["S2", str(-errno.EAGAIN), "1"] in lines
            assert ["S5", str(-errno.EINVAL), "1"] in lines
        for p in packets:
            original = held[int(p[1])]
            assert p[5:-3] == original[5:-3] and p[-3:] == ["1", "1", "1"], (label, p, original)
        if label == "default":
            assert all(p[2:5] == [held[int(p[1])][3]] * 2 + [held[int(p[1])][4]] for p in packets)
        if label == "state":
            assert [list(map(int, p[2:5])) for p in packets] == [[11*n, 13*n, 7*n] for n in range(1, 9)]
        if label == "override-state":
            assert [list(map(int, p[2:4])) for p in packets] == [[5, 13], [66, 66], [10, 26]]
        if label == "eval-order":
            prints = [float(row.rsplit(" ", 1)[1]) for row in stderr.splitlines() if row.startswith("[Eval ")]
            assert prints == [k + n for n in range(8) for k in (1000, 2000, 3000, 4000)]
        if label == "round":
            assert [list(map(int, p[2:4])) for p in packets] == [[4, -2], [-4, 2]] * 4
        if label == "empty":
            assert received == [-errno.EAGAIN, END, END, -errno.EAGAIN, END]
        if faults:
            assert ["shells", "3", "0"] in lines
        if label.startswith("refusal"):
            assert received == [-errno.EAGAIN, -errno.ENOMEM, 0, 0, END]
            assert [list(map(int, p[1:5])) for p in packets] == [[4, 1, 2028, 1], [5, 2, 901, 2]]
            assert ["R", str(-errno.ENOMEM), "0"] in lines
        totals["cases"] += 1
        totals["packets"] += len(packets)
        totals["receive_calls"] += len(received)
        totals["invalid_init"] += int(label.startswith("invalid"))
        totals["refusal_cases"] += int(label.startswith("refusal"))
        totals["shell_refusals"] += int(label.startswith("shell"))
        (traces / (label.replace("/", "_") + ".txt")).write_text(stdout + stderr)
    return dict(ffmpeg="8.1.1", registered_checked_roots=roots, **totals)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    for path in ("stock", "checked", "exports", "out"):
        p.add_argument("--" + path, type=Path, required=True)
    p.add_argument("--cc", default="cc")
    print(json.dumps(compare(p.parse_args()), indent=2))
