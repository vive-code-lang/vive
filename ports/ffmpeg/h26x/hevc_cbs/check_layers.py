"""Verify lossless handling of undecoded enhancement NALs through CBS, AVBSF and both decoded views."""
import argparse
from pathlib import Path
import re
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
PORT = HERE.parents[1]
sys.path[:0] = [str(PORT), str(PORT / "upstream")]
from h26x.hevc_cbs.check import compile_options
from h26x.hevc_cbs.conformance import fate_commands
from qoi_upstream_check import link_line


def ownership(build, out):
    obj, exe = out / "layers.o", out / "layers"
    subprocess.run(["cc", "-std=c11", "-O2", "-DHAVE_AV_CONFIG_H", "-I", build, "-I", build / "src",
                    *compile_options(build), "-c", HERE / "layers.c", "-o", obj], check=True)
    args = [x for x in link_line(build) if not x.endswith(".o")]
    args.insert(1, obj)
    args[args.index("-o") + 1] = exe
    subprocess.run(args, cwd=build, check=True)
    return subprocess.check_output([exe])


def units(data):
    return [nal.rstrip(b"\x00") for nal in re.split(rb"\x00\x00+\x01", data)[1:]]


def kind(nal):
    return (nal[0] >> 1) & 63


def layer(nal):
    return ((nal[0] & 1) << 5) | (nal[1] >> 3)


def run(stock, native, checked, samples):
    names = ["MVHEVCS_" + tag for tag in "ABEF"]
    with tempfile.TemporaryDirectory() as tmp:
        out = Path(tmp)
        p = [ownership(b, out) for b in (stock, native, checked)]
        if p[1] != p[2] or not p[0].startswith(b"units 1 ") or not p[1].startswith(b"units 4 "):
            raise ValueError(f"unexpected fragment ownership: {p!r}")
        if b" 39,0,1 1,0,1 40,0,1" not in p[1] or b"references after free 1" not in p[1]:
            raise ValueError("enhancement NALs did not retain their input and release it on reset")
        print("CBS preserves all three opaque NALs while editing a base SEI and releases their input")
        authored = out / "samples" / "hevc-conformance"
        authored.mkdir(parents=True)
        refs = ["hevc-conformance-" + n for n in names]
        commands = fate_commands(checked, authored.parent, refs)
        for n, ref in zip(names, refs):
            path = samples / "hevc-conformance" / (n + ".bit")
            original = units(path.read_bytes())
            enhancement = [u for u in original if layer(u) and kind(u) not in (32, 33, 34)]
            base_sps = [u for u in original if not layer(u) and kind(u) == 33]
            for edit in ("hevc_metadata", "hevc_metadata=aud=insert", "hevc_metadata=sample_aspect_ratio=4/3"):
                def filtered(build):
                    return subprocess.check_output([build / "ffmpeg", "-nostdin", "-v", "error", "-xerror",
                        "-f", "hevc", "-i", path, "-c:v", "copy", "-bsf:v", edit, "-f", "hevc", "pipe:1"])
                old, corrected, result = [filtered(b) for b in (stock, native, checked)]
                kept = units(result)
                if not enhancement or corrected != result or old == result:
                    raise ValueError(f"{n}: corrected builds did not preserve a previously dropped layer")
                if [u for u in kept if layer(u) and kind(u) not in (32, 33, 34)] != enhancement:
                    raise ValueError(f"{n}: opaque NAL bytes or order changed")
                if "aspect" in edit:
                    if [u for u in kept if not layer(u) and kind(u) == 33] == base_sps:
                        raise ValueError(f"{n}: base SPS edit did not take effect")
                elif [u for u in kept if kind(u) != 35] != [u for u in original if kind(u) != 35]:
                    raise ValueError(f"{n}: original NALs changed during delimiter editing")
                if "aud=insert" in edit:
                    (authored / path.name).write_bytes(result)
                    (out / "tests/data/fate").mkdir(exist_ok=True, parents=True)
                    subprocess.run(commands[ref], cwd=out, check=True)
                    if (out / "tests/data/fate" / (ref + ".rep")).read_text().split(":")[:2] != [ref, "0"]:
                        raise ValueError(f"{n}: incomplete decoded result")
            def timestamps(build):
                return subprocess.check_output([build / "ffmpeg", "-nostdin", "-v", "error", "-f", "hevc", "-i",
                    path, "-c:v", "copy", "-bsf:v", "dts2pts", "-f", "framecrc", "pipe:1"])
            a, b = [timestamps(d) for d in (native, checked)]
            if a != b or not any(row and row[:1] != b"#" for row in a.splitlines()):
                raise ValueError(f"{n}: timestamp filter did not retain packet payloads and timestamps")
            print(f"{n}: {len(enhancement)} enhancement NALs preserved, both decoded views match FATE, dts2pts matches")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    for name in ("stock", "corrected_native", "checked", "samples"):
        p.add_argument(name, type=Path)
    a = p.parse_args()
    run(a.stock.resolve(), a.corrected_native.resolve(), a.checked.resolve(), a.samples.resolve())
