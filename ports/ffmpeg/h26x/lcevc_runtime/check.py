"""Exercise FFmpeg's LCEVC enhancement postprocessor with a real decoder SDK."""
import argparse
import os
from pathlib import Path
import re
import shlex
import struct
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
PORT = HERE.parents[1]
sys.path[:0] = [str(PORT), str(PORT / "upstream")]
from h26x.lcevc_runtime.build import ROOTS
from h26x.tests.lcevc_sdk import seeded_cli, seeded_objects
from qoi_upstream_check import link_line

UNIT = "libavcodec/lcevcdec"
HOOKS = {
    "LCEVC_CreateDecoder": "create", "LCEVC_InitializeDecoder": "init",
    "LCEVC_DefaultPictureDesc": "desc", "LCEVC_AllocPictureExternal": "picture",
    "av_frame_clone": "clone", "LCEVC_SetPictureUserData": "user_data",
    "LCEVC_SendDecoderBase": "base", "LCEVC_SendDecoderPicture": "send",
    "LCEVC_ReceiveDecoderPicture": "receive", "LCEVC_GetPictureDesc": "result_desc",
    "LCEVC_FreePicture": "free", "LCEVC_ReceiveDecoderBase": "receive_base",
    "LCEVC_SynchronizeDecoder": "synchronize",
}


def program(build, work, label, corrected=False):
    rel = Path(UNIT + ".c")
    target = UNIT + ".o"
    for dep in (Path("src") / rel, (build / "src").resolve() / rel):
        listing = subprocess.check_output(["make", "-snW", str(dep), "V=1", target], cwd=build, text=True)
        recipes = [shlex.split(row) for row in listing.splitlines() if f" -o {target} " in row]
        if recipes:
            break
    base, = recipes
    native = (build / "src").resolve()
    unit = native / rel
    if corrected:
        overlay = work / "corrected-source"
        unit = overlay / rel
        unit.parent.mkdir(parents=True)
        unit.write_bytes((native / rel).read_bytes())
        subprocess.run(["git", "apply", HERE / "native-shutdown.patch"], cwd=overlay,
                       env=os.environ | {"GIT_CEILING_DIRECTORIES": str(work)}, check=True)
    objects = []
    for name, source, flags in (
        ("probe", HERE / "probe.c", []),
        ("injected", unit, ["-I", str(native / "libavcodec"), *(f"-D{k}=probe_{v}" for k, v in HOOKS.items())]),
    ):
        obj = work / f"{label}-{name}.o"
        args = base.copy()
        args[args.index("-o") + 1] = str(obj)
        if "-MF" in args:
            args[args.index("-MF") + 1] = str(obj.with_suffix(".d"))
        args[next(i for i, arg in enumerate(args) if arg.endswith(str(rel)))] = str(source)
        args[1:1] = flags
        subprocess.run(args, cwd=build, check=True)
        objects.append(obj)
    exe = work / label
    args = [v for v in link_line(build) if not v.endswith(".o")]
    args[1:1] = objects
    args[args.index("-o") + 1] = exe
    subprocess.run(args, cwd=build, check=True)
    return exe


def decode(program, path, export=False, decoder=None, stable_dither=False):
    params = ["-c:v", decoder] if decoder else []
    if stable_dither:
        # The SDK also seeds each slice with its frame PTS. A zero seed uses
        # the wall clock even when the global dither table has a fixed seed.
        params += ["-copyts", "-itsoffset", "10"]
    if export:
        params += ["-export_side_data", "+enhancements"]
    proc = subprocess.run([program, "-hide_banner", "-nostdin", "-nostats", "-v", "debug",
                           "-xerror", "-threads", "1", *params, "-i", path, "-map", "0:v:0",
                           "-fps_mode", "passthrough", "-c:v", "rawvideo", "-threads", "1",
                           "-f", "framecrc", "pipe:1"],
                          check=True, capture_output=True)
    # Matroska can decode an AV1 picture while probing the input. Count
    # pictures from the transcoding decoder after FFmpeg maps its streams.
    transcode = proc.stderr.partition(b"Stream mapping:")[2]
    pictures = [m[1] for line in transcode.splitlines()
                if (m := re.search(rb"(out PTS .* hasEnhancement \d+, enhanced \d+)", line))]
    return proc.stdout, pictures


def group_client(build, work):
    obj, exe = work / "group.o", work / ("dual-" + build.name)
    subprocess.run([os.environ.get("CC", "cc"), "-std=c11", "-O2", "-I", build, "-I", build / "src",
                    "-c", HERE / "dual_group.c", "-o", obj], check=True)
    args = [v for v in link_line(build) if not v.endswith(".o")]
    args[1:1] = [obj, *seeded_objects(build, work, "group-" + build.name)]
    args[args.index("-o") + 1] = exe
    subprocess.run(args, cwd=build, check=True)
    return exe


def run(stock, checked, samples, av1):
    names = subprocess.check_output(["nm", "-u", checked / (UNIT + ".o")], text=True).split()
    if {s.lstrip("_") for s in names if s.lstrip("_").startswith("vive_lcr_")} != {"vive_" + r for r in ROOTS}:
        raise ValueError("the decoder postprocessor is missing registered Surface roots")
    avc = samples / "L_H264_640x360p_8bit8bit_2D_dd.ts"
    with tempfile.TemporaryDirectory() as tmp:
        progs = [program(d, Path(tmp), name) for d, name in ((stock, "stock"), (checked, "checked"))]
        records = []
        for path in sorted(samples.glob("*.lcevc")):
            raw = path.read_bytes()
            records += [raw[:n] for n in range(min(len(raw), 128))] + [raw]
            records += [b"\x00\x00\x01" + n for n in re.split(rb"\x00\x00+\x01", raw) if n]
        tape = b"".join(struct.pack(">I", len(data)) + data for data in records)
        with tempfile.TemporaryFile() as inp:
            inp.write(tape)
            observed = []
            for prog in progs:
                inp.seek(0)
                observed.append(subprocess.check_output([prog, "parse"], stdin=inp))
        if observed[0] != observed[1] or b"parse 0 640 360" not in observed[0]:
            raise ValueError("enhancement geometry, parse refusal, or context allocation differs")
        corrected = program(stock, Path(tmp), "corrected-native", corrected=True)
        original = subprocess.check_output([progs[0], "pending", avc])
        if b"released refs 2 injected 1" not in original:
            raise ValueError("the native async shutdown control did not retain the base-frame reference")
        cases = ("none", "no-side", "create", "init", "base-desc", "base-picture", "clone", "user-data",
                 "base", "output-desc", "output-picture", "output", "receive", "result-desc", "pending")
        for fault in cases:
            a, b = [subprocess.check_output([prog, fault, avc]) for prog in (corrected, progs[1])]
            if a != b or b"released refs 1" not in a:
                raise ValueError(f"{fault}: stock {a!r}, Surface {b!r}")
        print(f"{len(records)} geometry records, 12 refused/retried sizes and {len(cases)} SDK lifetimes match")
        group_programs = [group_client(d, Path(tmp)) for d in (stock, checked)]
        for path in sorted(samples.glob("*_dualTrack.ts")):
            a, b = [subprocess.check_output([p, path]) for p in group_programs]
            if not a or a != b:
                raise ValueError(f"paired enhancement-track pixels differ for {path.name}")
            print(f"{path.name}: {len(a)} enhanced plane bytes match after joining the stream group by PTS")
        deterministic = [seeded_cli(d, Path(tmp), "ffmpeg-" + d.name) for d in (stock, checked)]
        paths = sorted(samples.glob("*.ts"))
        if av1:
            paths.extend(samples.glob("*.mkv"))
        for path in paths:
            decoder = av1 if path.suffix == ".mkv" else None
            shipping = [decode(d / "ffmpeg", path, decoder=decoder) for d in (stock, checked)]
            layouts = [re.sub(rb", 0x[0-9a-fA-F]+(?=\n)", b"", crc) for crc, _ in shipping]
            if layouts[0] != layouts[1] or shipping[0][1] != shipping[1][1]:
                raise ValueError(f"registered frame geometry, timing or SDK status differs for {path.name}")
            original, result = (decode(exe, path, decoder=decoder, stable_dither=True) for exe in deterministic)
            if original != result or not original[0].startswith(b"#software:"):
                raise ValueError(f"decoded output differs for {path.name}")
            frames = sum(line.startswith(b"0,") for line in original[0].splitlines())
            enhanced = sum(b"hasEnhancement 1, enhanced 1" in pic for pic in original[1])
            if "dualTrack" in path.name:
                if not frames or enhanced:
                    raise ValueError(f"unexpected standalone base-track output for {path.name}")
            else:
                plain, _ = decode(stock / "ffmpeg", path, export=True, decoder=decoder)
                if not frames or enhanced != frames or plain == original[0]:
                    raise ValueError(f"SDK enhancement was not observed for {path.name}")
            print(f"{path.name}: {frames} frame CRCs match, {enhanced} enhanced")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    for arg in ("stock", "checked", "samples"):
        p.add_argument(arg, type=Path)
    p.add_argument("--av1-decoder", help="registered software AV1 decoder for the Matroska enhancement sample")
    a = p.parse_args()
    run(a.stock.resolve(), a.checked.resolve(), a.samples.resolve(), a.av1_decoder)
