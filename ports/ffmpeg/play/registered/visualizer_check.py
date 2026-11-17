"""Compare FFplay's sample ring, FFT input and output, and rendered frames."""

import argparse
from concurrent.futures import ThreadPoolExecutor
import filecmp
import os
from pathlib import Path
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from schedule_check import build_actor


def observe(build, work, mode, env):
    output = work / mode
    output.mkdir(parents=True, exist_ok=True)
    program = build_actor(build / mode, output, Path(__file__).with_suffix(".c"))
    trace = output / "visualizer.bin"
    with trace.open("wb") as samples, (output / "ffplay.log").open("wb") as log:
        subprocess.run([program], env=env, stdout=samples, stderr=log, check=True)
    return trace


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, required=True, help="combined FFmpeg stock/vive build")
    parser.add_argument("--sdl-prefix", type=Path, required=True)
    parser.add_argument("--work", type=Path, required=True)
    args = parser.parse_args()
    lib = str(args.sdl_prefix.resolve() / "lib")
    env = os.environ | {"SDL_VIDEODRIVER": "dummy", "SDL_RENDER_DRIVER": "software",
                        "LD_LIBRARY_PATH": lib, "DYLD_LIBRARY_PATH": lib}
    with ThreadPoolExecutor() as pool:
        results = [pool.submit(observe, args.build.resolve(), args.work.resolve(), mode, env)
                   for mode in ("stock", "vive")]
        stock, vive = (result.result() for result in results)
    if not filecmp.cmp(stock, vive, shallow=False):
        raise ValueError(f"FFplay observations differ. Compare {stock} and {vive}.")
    print(f"164 frames and two ring updates matched across {stock.stat().st_size:,} bytes.")


if __name__ == "__main__":
    main()
