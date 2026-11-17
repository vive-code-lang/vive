"""Exercise FFplay session construction, normal exit and partial teardown."""
import argparse
import json
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[2]))
from play.upstream.observer import observed_player
from play.upstream.reader.check import fixture


def inject(source):
    helpers = "static const char *input_filename;"
    after_stream_open = "static void show_usage(void)\n{"
    assert source.count(helpers) == source.count(after_stream_open) == 1
    source = source.replace(helpers, helpers + "\n" + (HERE / "tests/faults.h").read_text())
    # Both startup implementations call the same native FFplay entry.
    wrapper = """
static VideoState *observed_stream_open(const char *name, const AVInputFormat *format)
{
    observed_main = SDL_ThreadID();
    opening = 1;
    VideoState *state = stream_open(name, format);
    opening = 0;
    return state;
}
#define stream_open observed_stream_open
"""
    return source.replace(after_stream_open, wrapper + "\n" + after_stream_open)


def run(exe, media, extra, env, trace, denial):
    trace.unlink(missing_ok=True)
    cmd = [exe, "-hide_banner", "-autoexit", "-nostats", "-noframedrop", *extra, media]
    r = subprocess.run(cmd, capture_output=True, env=env | {"VIVE_SESSION_TRACE": str(trace),
                       "VIVE_SESSION_DENY": denial}, timeout=12)
    errors = [line.decode(errors="replace") for line in r.stderr.splitlines()
              if b"Failed to initialize VideoState" in line or b"-volume=" in line]
    return dict(exit=r.returncode, errors=errors, calls=trace.read_text().splitlines()
                if trace.exists() else [])


def main():
    p = argparse.ArgumentParser(description=__doc__)
    for opt in ("stock", "vive", "encoder", "sdl-prefix", "out"):
        p.add_argument("--" + opt, required=True, type=Path)
    args = p.parse_args()
    d = args.out.resolve(); d.mkdir(exist_ok=True, parents=True)
    media = fixture(args.encoder, d)
    env = os.environ | {"SDL_VIDEODRIVER": "dummy", "SDL_AUDIODRIVER": "dummy", "SDL_RENDER_DRIVER": "software"}
    for key in ("DYLD_LIBRARY_PATH", "LD_LIBRARY_PATH"):
        env[key] = str(args.sdl_prefix.resolve() / "lib") + os.pathsep + env.get(key, "")
    arms = {arm: observed_player(exe, d / arm, inject) for arm, exe in (("stock", args.stock), ("vive", args.vive))}
    cases = []
    for name, ids in (("state", (1,)), ("filename", (1,)), ("frame", (1, 4, 20)),
                      ("mutex", range(1, 7)), ("cond", range(1, 8)), ("fifo", range(1, 4)), ("thread", (1,))):
        cases.extend((f"{name}:{i}", [], f"{name}:{i}") for i in ids)
    cases += [(label, options, "") for label, options in [
        ("normal", []), ("volume-low", ["-volume", "-7"]), ("volume-high", ["-volume", "400"]),
        ("background-none", ["-video_bg", "none"]), ("background-tiles", ["-video_bg", "tiles"]),
        ("background-color", ["-video_bg", "red"]), ("background-refused", ["-video_bg", "__invalid__"])]]
    rows = {}
    for label, options, denial in cases:
        results = [run(exe, media, options, env, d / (arm + "-" + label.replace(":", "-") + ".trace"), denial)
                   for arm, exe in arms.items()]
        stock, candidate = results
        if denial or label == "background-refused":
            assert candidate["exit"] == 0 and "Failed to initialize VideoState!" in candidate["errors"], (label, candidate)
            if denial:
                assert denial.replace(":", " ") in candidate["calls"]
            for acquired, freed in (("state","free-state"), ("name","free-name"), ("frame","free-frame"),
                                    ("fifo","free-fifo"), ("mutex","destroy-mutex"), ("cond","destroy-cond")):
                assert candidate["calls"].count("new-" + acquired + " 1") == candidate["calls"].count(freed + " 1"), (label, acquired, candidate)
            if stock["exit"] >= 0:
                assert stock["exit"] == candidate["exit"] and stock["errors"] == candidate["errors"], (label, results)
            rows[label] = {"stock_exit": stock["exit"], "vive": candidate, "stock_calls": stock["calls"]}
        else:
            assert stock == candidate, (label, results)
            assert not any("Failed to initialize" in message for message in candidate["errors"])
            rows[label] = candidate
    (d / "qualification.json").write_text(json.dumps(rows, indent=2) + "\n")
    print(f"{len(rows)} session setup, renderer configuration and teardown cases qualified")


if __name__ == "__main__":
    main()
