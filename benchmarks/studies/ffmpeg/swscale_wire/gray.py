"""Observe the original grayscale resize outputs and the two FFmpeg CPU dispatches."""
import argparse
import ctypes
import importlib.util
import json
from pathlib import Path
import random
import shlex
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from run import PORT, REVISIONS, ROOT, git_files, products, resize_stock, value_compiler

spec = importlib.util.spec_from_file_location("swscale_gray_profile", PORT / "gray-horizontal/profile.py")
profile = importlib.util.module_from_spec(spec)
spec.loader.exec_module(profile)


def checked_forms(args, role, work):
    core = value_compiler(args.repo, REVISIONS[role], args.cache, args.lake,
                          getattr(args, role + "_core"), ("nativeC",))
    issuer = core / ".lake/build/bin/nativeC"
    old = work / "historical"
    git_files(args.repo, profile.REV, ["ports/ffmpeg/swscale"], old)
    port = old / "ports/ffmpeg/swscale"
    shipping_source = args.cache / role / "source/ports/ffmpeg/swscale/resize.vive"
    if "import storage" not in shipping_source.read_text().splitlines():
        for source in port.glob("*.vive"):
            source.write_text(source.read_text().removeprefix("import storage\n"))
    historical = subprocess.check_output([issuer, "export", port / "resize.vive",
                                          "sws_resize", "vive_sws_resize"], text=True)
    counted = profile.instrument(historical).replace(
        profile.intro, profile.intro + "\n#undef MEASURE\n#define MEASURE(slot, expr) (++stage[slot], (expr))\n", 1)
    sources = {"shipping": (work / "vive_sws_resize.c").read_text(),
               "historical": historical, "five_stages": counted}
    return {name: profile.library(work, source, name, issuer) for name, source in sources.items()}


def flat_frames(forms, source, mode, dims):
    sw, sh, dw, dh = dims
    src = (ctypes.c_ubyte * len(source)).from_buffer_copy(source)
    frames = {}
    for name, (lib, fn) in forms.items():
        dst = (ctypes.c_ubyte * (dw * dh))()
        written = ctypes.c_uint64()
        stages = (ctypes.c_uint64 * 5).in_dll(lib, "stage") if name == "five_stages" else ()
        before = list(stages)
        if not fn(src, len(src), dst, len(dst), 2, mode, *dims, sw, dw, ctypes.byref(written)) or written.value != len(dst):
            raise ValueError((name, dims, "incomplete checked grayscale frame"))
        calls = [new - old for new, old in zip(stages, before)]
        if stages and calls != [1] * 5:
            raise ValueError((name, dims, calls))
        frames[name] = {"wire": bytes(dst).hex(), "written": written.value, "stage_calls": calls}
    return frames


def frame_probe(exe, case, tag, inp, dims, mode, dispatch):
    sw, sh, dw, dh = dims
    stock = case / (tag + ".stock")
    checked = case / (tag + ".checked")
    cmd = [exe, inp, stock, checked, dw, -1, -1, int(dispatch == "scalar"), 2, sw, sh, dh, mode]
    if dispatch == "accurate":
        cmd.append("accurate")
    region = list(map(int, subprocess.check_output(list(map(str, cmd)), text=True).split()))
    return stock, stock.read_bytes(), checked.read_bytes(), region


def observe(args, work):
    work.mkdir(parents=True, exist_ok=True)
    scalar = work / "ffmpeg-scalar"
    scalar.write_text("#!/bin/sh\nexec " + shlex.quote(str(args.ffmpeg)) + ' -cpuflags 0 "$@"\n')
    scalar.chmod(0o755)
    clients = {role: products(args, role, work / role) for role in args.roles}
    forms = {role: checked_forms(args, role, work / role) for role in args.roles}
    rows = []
    for dims in ((32, 4, 16, 4), (64, 18, 21, 7)):
        sw, sh, dw, dh = dims
        seed = 3 + sw * 7919 + sh * 17 + 2
        data = random.Random(seed).randbytes(sw * sh)
        for mode, name in ((1, "bilinear"), (2, "bicubic")):
            case = work / f"{name}-{sw}"
            case.mkdir()
            inp = case / "input"
            inp.write_bytes(data)
            stock = {dispatch: resize_stock(exe, data, 2, dims, name)
                     for dispatch, exe in (("native", args.ffmpeg), ("scalar", scalar))}
            checked = {role: flat_frames(forms[role], data, mode, dims) for role in args.roles}
            calls = []
            accurate = []
            accurate_cli = resize_stock(args.ffmpeg, data, 2, dims, name + "+accurate_rnd") if sw == 64 else None
            for role, programs in clients.items():
                if any(bytes.fromhex(form["wire"]) != stock["scalar"] for form in checked[role].values()):
                    raise ValueError((role, dims, name, "scalar frame"))
                for dispatch, gold in stock.items():
                    stock_file, expected, actual, region = frame_probe(
                        programs["probe"], case, role + "-" + dispatch, inp, dims, mode, dispatch)
                    if expected != gold or actual.hex() != checked[role]["shipping"]["wire"]:
                        raise ValueError((role, dims, name, dispatch, "registered and flat wires"))
                    probe = subprocess.run([programs[dispatch], "2", str(mode), *map(str, dims), inp, stock_file],
                                           capture_output=True, text=True)
                    if probe.returncode != int(actual != expected):
                        raise ValueError((role, dims, name, dispatch, probe.returncode))
                    calls.append(dict(role=role, dispatch=dispatch, region=region, stock_api=expected.hex(),
                                      checked_api=actual.hex(), returncode=probe.returncode, timed_rows=0))
                if accurate_cli is not None:
                    _, expected, actual, region = frame_probe(
                        programs["probe"], case, role + "-accurate", inp, dims, mode, "accurate")
                    if expected != accurate_cli or actual.hex() != checked[role]["shipping"]["wire"]:
                        raise ValueError((role, dims, name, "accurate-rounding wires"))
                    accurate.append(dict(role=role, region=region, stock_cli=accurate_cli.hex(),
                                         stock_api=expected.hex(), checked_api=actual.hex(),
                                         visible_differences=sum(a != b for a, b in zip(expected, actual))))
            diffs = [dict(offset=i, x=i % dw, y=i // dw, native=a, scalar_checked=b)
                     for i, (a, b) in enumerate(zip(stock["native"], stock["scalar"])) if a != b]
            rows.append(dict(dimensions=dims, filter=name, seed=seed, input_hex=data.hex(),
                             stock_cli={key: value.hex() for key, value in stock.items()}, checked=checked,
                             native_visible_differences=diffs, registered=calls, accurate_rounding=accurate))
    return dict(source=REVISIONS, historical=profile.REV, frames=rows)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--repo", type=Path, default=ROOT)
    p.add_argument("--cache", type=Path, default=Path(tempfile.gettempdir()) / "vive-swscale-wire")
    p.add_argument("--before-core", type=Path)
    p.add_argument("--after-core", type=Path)
    p.add_argument("--lake", default="lake")
    p.add_argument("--stock-build", type=Path, required=True)
    p.add_argument("--ffmpeg", type=Path, required=True)
    p.add_argument("--roles", nargs="+", choices=REVISIONS, default=list(REVISIONS))
    p.add_argument("--artifacts", type=Path, help="keep checked units, registered clients and frame files in a fresh directory")
    p.add_argument("--out", type=Path)
    args = p.parse_args()
    args.stock_build = args.stock_build.absolute()
    args.ffmpeg = args.ffmpeg.absolute()
    with tempfile.TemporaryDirectory(prefix="vive-swscale-gray-") as tmp:
        result = observe(args, args.artifacts or Path(tmp))
    body = json.dumps(result, indent=2) + "\n"
    if args.out:
        args.out.write_text(body)
    else:
        print(body, end="")


if __name__ == "__main__":
    main()
