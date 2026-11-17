"""Compare real FFplay Vulkan presentation, pixel readback and error handling."""
import argparse
from dataclasses import dataclass
import json
import os
from pathlib import Path
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent
TESTS = HERE / "tests"
sys.path.insert(0, str(HERE.parents[2]))
from play.upstream.observer import make_command
from play.upstream.renderer.tests.scenarios import device_cases, frame_cases


def compile_unit(build, source, obj):
    original = "fftools/ffplay_renderer.o"
    args = make_command(build, original, ["-B"], original)
    outputs = {original: str(obj), "fftools/ffplay_renderer.d": str(obj.with_suffix(".d"))}
    args = [str(source) if arg.endswith("/fftools/ffplay_renderer.c") else outputs.get(arg, arg) for arg in args]
    subprocess.run([*args, "-iquote", str((build / "src/fftools").resolve())], cwd=build, check=True)


def test_executable(build, directory, driver, headers=(), trailer=None):
    directory.mkdir(parents=True, exist_ok=True)
    unit = "fftools/ffplay_renderer.o"
    player = "fftools/ffplay.o"
    replacements = {}
    if headers:
        source = (build / "src/fftools/ffplay_renderer.c").read_text()
        marker = "} RendererContext;"
        assert source.count(marker) == 1
        source = source.replace(marker, marker + "\n" + "\n".join(p.read_text() for p in headers))
        if trailer:
            source += "\n" + trailer.read_text()
        observed = directory / "ffplay_renderer.c"
        observed.write_text(source)
        obj = directory / "renderer.o"
        compile_unit(build, observed, obj)
        replacements[unit] = str(obj)
    if driver:
        obj = directory / "driver.o"
        compile_unit(build, driver, obj)
        replacements[player] = str(obj)
    exe = directory / ("driver" if driver else "ffplay")
    args = make_command(build, "ffplay_g", ["-W", player], "ffplay_g")
    args = [str(exe) if a == "ffplay_g" else replacements.get(a, a) for a in args
            if not (driver and a.startswith("fftools/") and a.endswith(".o") and a not in (player, unit))]
    subprocess.run(args, cwd=build, check=True)
    return exe


@dataclass(frozen=True)
class Picture:
    pts: int
    route: str
    width: int
    height: int
    format: str
    pixels: bytes


def read_frames(file):
    frames = []
    with file.open("rb") as stream:
        while header := stream.readline():
            pts, route, width, height, fmt, size = header.decode().split()
            pixels = stream.read(int(size))
            assert len(pixels) == int(size)
            frames.append(Picture(int(pts), route, int(width), int(height), fmt, pixels))
    return frames


def capture(exe, args, env, prefix):
    pixels = prefix.with_suffix(".pixels")
    pixels.unlink(missing_ok=True)
    run = subprocess.run([exe, *args], env=env | {"VIVE_FFPLAY_PIXELS": str(pixels)},
                         capture_output=True, timeout=45)
    prefix.with_suffix(".stderr").write_bytes(run.stderr)
    assert b"Validation failed:" not in run.stderr, (prefix.name, "libplacebo validation")
    return run, read_frames(pixels) if pixels.exists() else []


def summarize(frames):
    return {"frames": len(frames), "observed_via": sorted({f.route for f in frames}),
            "equal_bytes": sum(len(f.pixels) for f in frames)}


def public_api(builds, work, env):
    arms = {arm: test_executable(build, work / arm, TESTS / "hardware.c", (TESTS / "pixels.h",))
            for arm, build in builds.items()}
    rows = []
    for mode in ("0", "1"):
        observed = []
        for name, exe in arms.items():
            run, frames = capture(exe, [mode], env, work / f"{name}-{mode}")
            observed.append((run.returncode, run.stdout.decode().splitlines(), frames))
        assert observed[0] == observed[1], (mode, "driver calls or presented pixels differ")
        status, calls, frames = observed[1]
        if status == 0:
            assert len(frames) == 6
            for frame in frames:
                stride = len(frame.pixels) // (frame.width * frame.height)
                colors = {frame.pixels[i:i+stride] for i in range(0, len(frame.pixels), stride)}
                assert len(colors) > 16, "the patterned NV12 image did not reach the target"
        rows.append(dict(create_by_placebo=mode, exit=status, calls=calls, **summarize(frames)))
    assert any(r["exit"] == 0 for r in rows), "no Vulkan device completed a presentation"
    return rows


def playback(builds, work, env, media):
    """A window-expose event may repaint a retained frame at the same PTS."""
    arms = {arm: test_executable(build, work / arm, None, (TESTS / "pixels.h",)) for arm, build in builds.items()}
    rows = []
    for mode in ("0", "1"):
        ordered = []
        counts = {}
        for arm, exe in arms.items():
            args = ["-hide_banner", "-autoexit", "-nostats", "-noframedrop", "-an", "-x", "64", "-y", "48",
                    "-vf", "showinfo", "-enable_vulkan", "-vulkan_params", "create_by_placebo=" + mode, media]
            run, frames = capture(exe, args, env, work / f"{arm}-{mode}")
            decoded = [(int(pts), crc.decode()) for pts, crc in re.findall(
                rb"\bpts:\s*(-?\d+).*?\bchecksum:([A-F0-9]+)", run.stderr)]
            assert run.returncode == 0 and decoded and frames, (arm, mode, run.returncode)
            distinct = [frame for i, frame in enumerate(frames) if i == 0 or frame != frames[i-1]]
            counts[arm] = len(frames)
            ordered.append((decoded, distinct))
        assert ordered[0] == ordered[1], (mode, "decoded frames or presented pixels differ")
        decoded, frames = ordered[1]
        rows.append(dict(create_by_placebo=mode, decoded=decoded, presentations=counts,
                         presentation_pts=[f.pts for f in frames], **summarize(frames)))
    return rows


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for key in ("stock", "vive", "out", "sdl-prefix"):
        parser.add_argument("--" + key, type=Path, required=True)
    parser.add_argument("--vulkan-prefix", type=Path, help="SDK containing the loader and libplacebo libraries")
    parser.add_argument("--icd", type=Path, help="Vulkan ICD manifest for this test")
    parser.add_argument("--faults", action="store_true", help="also exercise refusals and foreign-image transfers")
    parser.add_argument("--frames-only", action="store_true", help="exercise frame decisions without opening a GPU")
    parser.add_argument("--input", type=Path, help="also play this short video through both configured FFplay programs")
    args = parser.parse_args()
    work = args.out.resolve()
    work.mkdir(parents=True, exist_ok=True)
    env = os.environ.copy()
    prefixes = [args.sdl_prefix.resolve()]
    if args.vulkan_prefix:
        sdk = args.vulkan_prefix.resolve()
        prefixes.insert(0, sdk)
        for soname in ("libvulkan.1.dylib", "libvulkan.so.1"):
            if (sdk / "lib" / soname).exists():
                env.setdefault("SDL_VULKAN_LIBRARY", str(sdk / "lib" / soname))
    if args.icd:
        env["VK_DRIVER_FILES"] = str(args.icd.resolve())
    for key in ("DYLD_LIBRARY_PATH", "LD_LIBRARY_PATH"):
        env[key] = os.pathsep.join([*(str(p / "lib") for p in prefixes), env.get(key, "")])
    builds = {"stock": args.stock.resolve().parent, "vive": args.vive.resolve().parent}
    if args.frames_only or args.faults:
        print(f"{frame_cases(builds, work/'frames', env, test_executable)} frame cases verified")
    if args.frames_only:
        return
    if args.faults:
        print(f"{device_cases(builds, work/'devices', env, test_executable)} device cases verified")
    rows = public_api(builds, work, env)
    (work / "qualification.json").write_text(json.dumps(rows, indent=2) + "\n")
    print(json.dumps(rows, indent=2))
    if args.input:
        out = work / "playback"
        rows = playback(builds, out, env, args.input.resolve())
        (out / "qualification.json").write_text(json.dumps(rows, indent=2) + "\n")
        print(json.dumps(rows, indent=2))


if __name__ == "__main__":
    main()
