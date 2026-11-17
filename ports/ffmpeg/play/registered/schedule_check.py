"""Compare FFplay's queued-frame, external-clock and terminal status behavior."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import shlex
import subprocess

HERE = Path(__file__).resolve().parent
ACTORS = HERE.parents[3] / "benchmarks/studies/ffmpeg/reservation_products/filters/ffplay-callbacks/actors"


def build_command(directory, target, input_name):
    output = subprocess.check_output(["make", "-snW", input_name, "V=1", target],
                                     cwd=directory, text=True)
    return shlex.split(next(line for line in output.splitlines() if f" -o {target} " in line))


def instrument(source, actor):
    source = "int ffplay_original_main(int, char **);\n#define main ffplay_original_main\n" + source
    if actor == "images":
        # Upstream fixes the one-pass mode at build time. The original per-rectangle
        # branch uses member access on a pointer in two target coordinates.
        source = source.replace("#define USE_ONEPASS_SUBTITLE_RENDER 1", "#define USE_ONEPASS_SUBTITLE_RENDER 0")
        for axis in ("x", "y"):
            source = source.replace(f"rect.{axis} + sub_rect->{axis}", f"rect->{axis} + sub_rect->{axis}")
        return "#define vk_renderer_display ffplay_probe_vulkan\n" + source + (
            f'\n#undef main\n#include "{HERE / "image_paths.inc"}"\n')
    if actor == "clocks":
        clock = ("#include <stdint.h>\nstatic int64_t scheduler_time;\nstatic int scheduler_reads;\n"
                 "static int64_t scheduler_now(void) { ++scheduler_reads; return scheduler_time; }\n"
                 "#define av_gettime_relative scheduler_now\n")
        return clock + source + f'\n#undef main\n#include "{HERE / "clock_status.inc"}"\n'
    entry = "static int opt_add_vfilter("
    source = source.replace(entry, f'#include "{ACTORS / "picture-front-observe.h"}"\n'
                            "static void front_note_present(void) {}\n" + entry, 1)
    stamp = "static void update_video_pts(VideoState *is, double pts, int serial)\n{"
    source = source.replace(stamp, stamp + "\n    front_stamp(pts, serial);", 1)
    return source + (f'\n#undef main\n#define front_original_main ffplay_original_main\n'
                     f'#include "{ACTORS / "picture-front-actor.h"}"\n')


def build_actor(directory, output, unit, *, cflags=(), objects=()):
    directory, output = directory.resolve(), output.resolve()
    output.mkdir(parents=True, exist_ok=True)
    stock_dir = (directory / "src").resolve()
    obj, program = output / "ffplay.o", output / "observe"
    target = "fftools/ffplay.o"
    command = build_command(directory, target, "src/fftools/ffplay.c")
    command[1:1] = [f"-I{stock_dir / 'fftools'}", *cflags]
    command[command.index("-o") + 1] = obj
    command[command.index("-MF") + 1] = output / "ffplay.d"
    command[-1] = unit
    subprocess.run(command, cwd=directory, check=True)
    link = build_command(directory, "ffplay_g", target)
    pos = link.index(target)
    link[pos:pos + 1] = [obj, *objects]
    link[link.index("-o") + 1] = program
    subprocess.run(link, cwd=directory, check=True)
    return program


def observe(directory, output, actor, env, *, source=None, cflags=(), objects=()):
    output.mkdir(parents=True, exist_ok=True)
    source = source or directory / "src/fftools/ffplay.c"
    unit = output.resolve() / "ffplay.c"
    unit.write_text(instrument(source.read_text(), actor))
    program = build_actor(directory, output, unit, cflags=cflags, objects=objects)
    args = [program]
    if actor == "pictures":
        args += ["--picture-front", output / "pictures.rgba"]
    run = subprocess.run(args, env=env, cwd=output, capture_output=True)
    (output / "stdout").write_bytes(run.stdout)
    (output / "stderr").write_bytes(run.stderr)
    run.check_returncode()
    return (run.stdout, (output / "pictures.rgba").read_bytes()) if actor == "pictures" else (run.stdout, run.stderr)


def compare(build, work, env, registrations=None):
    registrations = registrations or {}
    with ThreadPoolExecutor() as jobs:
        runs = {(actor, arm): jobs.submit(observe, build / arm, work / f"{actor}-{arm}", actor, env,
                                          **registrations.get(arm, {}))
                for actor in ("clocks", "pictures", "images") for arm in ("stock", "vive")}
        receipts = {}
        for actor in ("clocks", "pictures", "images"):
            original, checked = (runs[actor, arm].result() for arm in ("stock", "vive"))
            if original != checked:
                raise ValueError(f"{actor} differs. Compare {work / (actor + '-stock')} and {work / (actor + '-vive')}")
            if actor == "images":
                receipts[actor] = {"presentation_bytes": len(original[0]), "stderr_bytes": len(original[1])}
            else:
                receipts[actor] = {"state_rows": len(original[0].splitlines()), "state_bytes": len(original[0]),
                                   "status_bytes" if actor == "clocks" else "rendered_bytes": len(original[1])}
    (work / "schedule.json").write_text(json.dumps(receipts, indent=2) + "\n")
    print(json.dumps(receipts))


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--build", type=Path, required=True, help="Combined builder's stock and vive directories.")
    cli.add_argument("--work", type=Path, required=True)
    args = cli.parse_args()
    compare(args.build, args.work, os.environ | {"SDL_VIDEODRIVER": "dummy", "SDL_AUDIODRIVER": "dummy",
                                                "SDL_RENDER_DRIVER": "software"})
