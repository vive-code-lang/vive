"""Compare registered telephony codecs with an independent stock FFmpeg 8.1.1."""
import argparse
import json
import os
from pathlib import Path
import platform
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from upstream.avclient import client_link
from upstream.build import PIN

FATE = {"g722": ("g722dec-1", "g722-encode"),
        "g726": tuple(f"g726-encode-{bits}bit" for bits in range(2, 6))}
CALLERS = {
    "g722": {"g722dec": {"g722_init", "g722_decode"},
             "g722enc": {"g722_init", "g722_settings", "g722_encode", "g722_trellis"}},
    "g726": {"g726": {"g726_reset", "g726_size", "g726_decode", "g726_encode"}},
}


def linked_client(build, dest, cc):
    cmd = client_link(build)
    cmd[cmd.index("ffprobe_g")] = str(dest)
    cmd[0] = cc
    cmd[1:1] = ["-I", str(build), "-I", str(build / "src"), str(HERE / "packets.c")]
    subprocess.run(cmd, cwd=build, check=True)


def native_roots(build, codec, checked):
    roots = {}
    for name, expected in CALLERS[codec].items():
        lines = subprocess.check_output(["nm", "-u", build / "libavcodec" / (name + ".o")],
                                        text=True).splitlines()
        found = {line.split()[-1].lstrip("_").removeprefix("vive_") for line in lines
                 if line.split() and line.split()[-1].lstrip("_").startswith("vive_" + codec)}
        if found != (expected if checked else set()):
            raise ValueError(f"{name} imported {sorted(found)}, checked={checked}")
        roots[name] = sorted(found)
    return roots


def fate(build, samples, names):
    args = ["make", "SAMPLES=" + str(samples), "TARGET_SAMPLES=" + str(samples)]
    reports = {}
    for name in names:
        # Re-execute even when a previous build left its FATE receipt on disk.
        subprocess.run([*args, "fate-" + name], cwd=build, check=True)
        receipt = (build / "tests/data/fate" / (name + ".rep")).read_text().strip()
        if receipt != name + ":0::":
            raise ValueError(f"{name} returned {receipt}")
        reports[name] = receipt
    return reports


def qualify(stock, vive, samples, out, codecs, cc):
    result = {"upstream": "FFmpeg 8.1.1", "revision": PIN, "system": platform.system(),
              "architecture": platform.machine(), "codecs": list(codecs), "arms": {}}
    for mode, build in (("stock", stock), ("vive", vive)):
        dest = out / mode
        dest.mkdir(parents=True, exist_ok=True)
        binary = dest / "public-packets"
        linked_client(build, binary, cc)
        records = result["arms"][mode] = {}
        for codec in codecs:
            roots = native_roots(build, codec, mode == "vive")
            receipts = fate(build, samples, FATE[codec])
            path = dest / (codec + ".bin")
            with path.open("wb") as output:
                process = subprocess.run([binary, codec], stdout=output, check=True)
            if mode == "vive" and path.read_bytes() != (out / "stock" / path.name).read_bytes():
                raise ValueError(f"public API transcript differs for {codec}")
            records[codec] = {"roots": roots, "fate": receipts, "public_api_exit": process.returncode,
                              "public_api_bytes": path.stat().st_size}
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--stock", type=Path, required=True)
    parser.add_argument("--vive", type=Path, required=True)
    parser.add_argument("--samples", type=Path, required=True,
                        help="FATE sample root containing g722/conf-adminmenu-162.g722")
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--codec", choices=tuple(FATE), action="append")
    parser.add_argument("--cc", default=os.environ.get("CC", "clang"))
    args = parser.parse_args()
    result = qualify(args.stock.resolve(), args.vive.resolve(), args.samples.resolve(),
                     args.out.resolve(), args.codec or tuple(FATE), args.cc)
    (args.out / "results.json").write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(result, indent=2))
