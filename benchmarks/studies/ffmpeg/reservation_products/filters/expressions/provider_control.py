#!/usr/bin/env python3
"""Build a diagnostic version of each expression leaf with its private C provider inlined."""
import argparse
import json
from pathlib import Path
import subprocess

KERNELS = ("ff_avexpr_bitwise", "ff_geq_integral_row")


def build_provider_control(built, kernel, output):
    product = json.loads((built / "build.json").read_text())["products"][kernel]
    original = product["arms"]["after"]
    obj = Path(original["object"])
    library = Path(original["library"])
    commands = json.loads((obj.parent / "commands.json").read_text())
    compile_main = next(cmd for cmd in commands if "-c" in cmd and cmd[-1] == str(obj))
    compile_provider = next(cmd for cmd in commands if "-c" in cmd and Path(cmd[-1]).name.startswith("after-"))
    link = next(cmd for cmd in commands if cmd[-1] == str(library))
    main_source = Path(compile_main[compile_main.index("-c") + 1])
    provider_source = Path(compile_provider[compile_provider.index("-c") + 1])

    output.mkdir(parents=True, exist_ok=True)
    source = output / (kernel + ".c")
    combined_object = output / (kernel + ".o")
    combined_library = output / (kernel + library.suffix)
    provider = provider_source.read_text().replace("bool ff_vive_", "static bool ff_vive_")
    source.write_text(provider + '\n#include "' + str(main_source) + '"\n')
    compile_combined = compile_main.copy()
    compile_combined[compile_combined.index("-c") + 1] = str(source)
    compile_combined[-1] = str(combined_object)
    subprocess.run(compile_combined, check=True)

    link_combined = [str(combined_object) if arg == str(obj) else arg
                     for arg in link if arg != compile_provider[-1]]
    link_combined[-1] = str(combined_library)
    subprocess.run(link_combined, check=True)
    return combined_library


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--built", type=Path, required=True, help="native benchmark build on this host")
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    for kernel in KERNELS:
        print(build_provider_control(args.built.resolve(), kernel, args.out.resolve()))


if __name__ == "__main__":
    main()
