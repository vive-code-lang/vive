"""Compare FFplay's real internal entry points in two configured player builds."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from play.upstream.observer import observed_player


def run_probe(player, fixture, work, env):
    def wrap(original):
        real_source = work / "upstream.inc"
        work.mkdir(parents=True, exist_ok=True)
        real_source.write_text(original)
        return f'#define VIVE_FFPLAY_SOURCE "{real_source}"\n#include "{fixture}"\n'
    binary = observed_player(player, work, wrap)
    result = subprocess.run([binary], capture_output=True, env=env)
    if result.returncode:
        (work / "stderr").write_bytes(result.stderr)
        (work / "output").write_bytes(result.stdout)
        result.check_returncode()
    return result.stdout


def main():
    p = argparse.ArgumentParser(description=__doc__)
    for name in ("stock", "vive", "sdl-prefix", "out"):
        p.add_argument("--" + name, required=True, type=Path)
    fixtures = {p.parent.name: p for p in HERE.glob("*/check.c")}
    fixtures["clock"] = HERE.parent / "clock/state_check.c"
    components = sorted(fixtures)
    p.add_argument("components", nargs="*", help="components to check: " + ", ".join(components))
    args = p.parse_args()
    work = args.out.resolve()
    lib = str(args.sdl_prefix.resolve() / "lib")
    env = os.environ | {"SDL_AUDIODRIVER": "dummy", "SDL_VIDEODRIVER": "dummy",
                        "SDL_RENDER_DRIVER": "software", "DYLD_LIBRARY_PATH": lib, "LD_LIBRARY_PATH": lib}
    results = {}
    for name in args.components or components:
        if name not in components:
            p.error(f"unknown component {name}")
        fixture = fixtures[name]
        directory = fixture.parent
        with ThreadPoolExecutor() as pool:
            outputs = list(pool.map(lambda pair: run_probe(pair[1], fixture,
                                                           work / name / pair[0], env),
                                    (("stock", args.stock), ("vive", args.vive))))
        if outputs[0] != outputs[1]:
            for label, data in zip(("stock", "vive"), outputs):
                (work / name / label / "output").write_bytes(data)
            raise ValueError(f"{name} differs; both transcripts are in {work / name}")
        item = {"matching_bytes": len(outputs[0])}
        if (directory / "refusal.c").is_file():
            item["refusals"] = run_probe(args.vive, directory / "refusal.c", work / name / "refusal", env).decode().strip()
        results[name] = item
        print(name, item, flush=True)
    (work / "results.json").write_text(json.dumps(results, indent=2) + "\n")


if __name__ == "__main__":
    main()
