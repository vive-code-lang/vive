"""Compare both FFmpeg binary16 encodings, table layouts and floating exception flags."""
import argparse
import json
from pathlib import Path
import shlex
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent


def observer(build, link, cc, work, software, flags=()):
    build = build.resolve()
    root = (build / "src").resolve()
    config = (build / "config.h").read_text()
    if software:
        config = config.replace("#define HAVE_FAST_FLOAT16 1", "#define HAVE_FAST_FLOAT16 0")
    (work / "config.h").write_text(config)
    cmd = [cc, "-std=c11", "-O2", *flags, "-I", work, "-I", build, "-I", root]
    if link:
        cmd.extend(("-I", link / "provider-headers", "-I", link))
    cmd.extend((HERE / "probe.c", root / "libavutil/half2float.c", root / "libavutil/float2half.c"))
    if link:
        cmd.append(link / "libvive_half_tables.a")
    cmd.append(build / "libavutil/libavutil.a")
    make = dict(line.split("=", 1) for line in (build / "ffbuild/config.mak").read_text().splitlines()
                if "=" in line and not line.startswith("#"))
    if link:
        cmd.extend(("-L", link))
    cmd.extend((*shlex.split(make.get("EXTRALIBS-avutil", "")), "-lm", "-o", work / "probe"))
    subprocess.run(cmd, check=True)
    return subprocess.check_output([work / "probe"])


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    for name in ("stock", "vive", "link"): p.add_argument("--" + name, type=Path, required=True)
    p.add_argument("--cc", default="clang")
    p.add_argument("--cflag", action="append", default=[])
    a = p.parse_args()
    receipt = {}
    with TemporaryDirectory(prefix="sws-half-") as temp:
        for force in (False, True):
            records = []
            for label, build, link in (("stock", a.stock, None), ("checked", a.vive, a.link.resolve())):
                w = Path(temp) / (label + str(force))
                w.mkdir()
                records.append(observer(build, link, a.cc, w, force, a.cflag))
            if records[0] != records[1]:
                if len(records[0]) != len(records[1]):
                    raise ValueError(f"binary16 control sizes differ: {[len(r) for r in records]}")
                i = next(i for i, (x, y) in enumerate(zip(*records)) if x != y)
                raise ValueError(f"binary16 software={force}, byte {i}: "
                                 f"stock={records[0][i]:02x}, checked={records[1][i]:02x}")
            receipt["software" if force else "configured"] = len(records[0])
    print(json.dumps({"matching_bytes": receipt, "binary16_encodings_per_mode": 65536,
                      "independent_binary32_inputs_per_mode": 65536,
                      "observed_and_composed_roundtrips_per_mode": 65536, "rounding_modes": 4}, indent=2))
