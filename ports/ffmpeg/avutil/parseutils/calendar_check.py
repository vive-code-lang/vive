"""Compare FFmpeg's public calendar APIs with an identical clock and local time zone."""
import argparse
from collections import Counter
import ctypes
from itertools import product
import json
import os
from pathlib import Path
import platform
import random
import shutil
import subprocess
import sys
import time

HERE = Path(__file__).resolve().parent
PORT = HERE.parents[1]
sys.path.insert(0, str(PORT))
from avutil.parseutils.build import library
from upstream.avclient import client_link


def strptime_cases():
    fields = {"%Y": ["0", "23", "2024"], "%m": ["01", "12", "13"], "%d": ["0", "9", "31", "32"],
              "%H": ["1", "23", "24"], "%J": ["1", "9999", "12345"], "%M": ["9", "59", "60"],
              "%S": ["07", "61"], "%T": ["1:2:3", "07:59:01", "1:72:2"], " ": ["", "\n\v", " "],
              "-": ["-", "_"], ":": [":", ","], "%%": ["%", "%%"]}
    rng = random.Random(44061)
    for _ in range(2600):
        fmt = rng.choices(list(fields), k=rng.randrange(2, 9))
        yield "".join(rng.choice(fields[x]) for x in fmt), "".join(fmt)
    for month in "January February March April May June July August September October November December".split():
        yield from product((month, month.lower(), month.upper(), month.swapcase(), month[:3], month[:4],
                            month[:3] + "BAD", month[:2], month + "x"), ("%b", "%B", "%h%Y"))
    yield from product(("", "0", "9999999", "%", "23:59:59"), ("%Q", "%", "%T%%", "%H%M%S"))


def time_cases():
    integers = ("", "0", "-12", "+17", "9999:59:59", "10000:1:1", "1:61", "1:59", "2:3:4", " -3",
                "9223372036854", "9223372036855", "9223372036854775", "9223372036854776",
                "9223372036854775807", "9223372036854775808", "-9223372036854775808")
    for number, frac, unit, sign in product(integers, ("", ".", ".01", ".1234567", ".775808", ".999999"),
                                             ("", "s", "ms", "us", "X"), ("", "-")):
        yield "duration", sign + number + frac + unit, 1, 0
    dates = ("", "1970-01-01", "19700101", "2020 - 02 - 29", "0001-01-01", "0000-01-01", "9999-01-01",
             "2019-02-30", "2024-03-10", "2024-11-03", "20240102", "2024-13-17", "??")
    for zone in ("UTC", "America/Los_Angeles", "Asia/Kathmandu", "Europe/Paris"):
        os.environ["TZ"] = zone
        time.tzset()
        for date, clock, suffix in product(dates, ("01:02:03", "T1234", "t01:02:03.9999998", " 1:2:3.",
                                                   "T02:30:00", "T01:30:00", "T23:59:60", ""),
                                           ("", "Z", "z", "+03", "-0659", "+1:45", "+00:60", "Z!")):
            yield "date", date + clock + suffix, 0, 1710080100123456
        for now, text in product((-2**63, -62167219200000000, -86400000001, -1, 0, 1710080100123456,
                                  1730625901123456, 2**63 - 1), ("now", "01:02:03Z", "235959Z", "23:59:59")):
            yield "clock", text, 0, now


def probes(stock, native, cc, work):
    src = (stock / "src").resolve()
    sdk = work / "sdk"
    archive = library(sdk, native, cc, native.resolve().parents[3] / "runtime")
    overlay = work / "overlay"
    unit = Path("libavutil/parseutils.c")
    (overlay / unit).parent.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(src / unit, overlay / unit)
    subprocess.run(["git", "apply", "--include=libavutil/parseutils.c", HERE / "ffmpeg.patch"],
                   cwd=overlay, env=os.environ | {"GIT_CEILING_DIRECTORIES": str(work)}, check=True)
    for arm, source in (("stock", src / unit), ("surface", overlay / unit)):
        shared = work / (arm + ".so")
        flags = client_link(stock)
        flags[0] = cc
        flags[flags.index("ffprobe_g")] = str(shared)
        flags[1:1] = ["-dynamiclib" if sys.platform == "darwin" else "-shared", "-std=c17", "-fPIC", "-O3",
                      "-D_POSIX_C_SOURCE=200809L", "-D_DARWIN_C_SOURCE", "-DHAVE_AV_CONFIG_H=1",
                      "-Dav_gettime=ff_calendar_test_clock", "-I.", "-Isrc", "-iquote", str(src / "libavutil"),
                      "-I" + str(HERE), "-I" + str(sdk), str(HERE / "calendar_probe.c"), str(source)]
        if arm == "surface":
            flags[1:1] = ["-DCONFIG_LIBVIVE_PARSEUTILS=1"]
            flags.append(str(archive))
        subprocess.run(flags, cwd=stock, check=True)
        probe = ctypes.CDLL(str(shared))
        probe.probe_strptime.argtypes = [ctypes.c_char_p, ctypes.c_char_p, ctypes.POINTER(ctypes.c_int32)]
        probe.probe_timegm.argtypes = [ctypes.POINTER(ctypes.c_int32)]
        probe.probe_timegm.restype = ctypes.c_int64
        probe.probe_time.argtypes = [ctypes.c_char_p, ctypes.c_int, ctypes.c_int64, ctypes.POINTER(ctypes.c_int64)]
        yield probe


def compare(arms):
    counts = Counter()

    def same(group, case, results):
        if results[0] != results[1]:
            raise ValueError((group, case, *results))
        counts[group] += 1

    for text, fmt in strptime_cases():
        results = []
        for arm in arms:
            row = (ctypes.c_int32 * 10)()
            arm.probe_strptime(text.encode(), fmt.encode(), row)
            results.append(tuple(row))
        same("strptime", (text, fmt), results)
    for year, month, day in product((-1901, -1900, -1899, -1800, -300, -34, 0, 68, 100, 124, 200, 800, 8099),
                                    (-13, -1, 0, 1, 2, 11, 12, 24), (-1, 0, 1, 31)):
        fields = (ctypes.c_int32 * 6)(year, month, day, 23, 59, 58)
        same("timegm", tuple(fields), [arm.probe_timegm(fields) for arm in arms])
    for group, text, mode, now in time_cases():
        results = []
        for arm in arms:
            row = (ctypes.c_int64 * 3)()
            arm.probe_time(text.encode(), mode, now, row)
            results.append(tuple(row))
        same(group, (text, mode, now, os.environ.get("TZ")), results)
    return counts


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--stock", type=Path, required=True, help="pinned FFmpeg build with ffprobe and src")
    cli.add_argument("--native", type=Path, default=PORT.parents[1] / "core/.lake/build/bin/nativeC")
    cli.add_argument("--cc", default=os.environ.get("CC", "clang"))
    cli.add_argument("--work", type=Path, required=True)
    args = cli.parse_args()
    work = args.work.resolve()
    work.mkdir(parents=True, exist_ok=True)
    counts = compare(list(probes(args.stock.resolve(), args.native, args.cc, work)))
    result = {"platform": platform.platform(), "checks": counts}
    (work / "calendar.json").write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(result))
