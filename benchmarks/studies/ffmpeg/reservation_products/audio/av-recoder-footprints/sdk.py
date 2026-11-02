"""Run the original builtin media builder with the release's recorded configure options."""
import argparse
from argparse import Namespace
import json
from pathlib import Path
import shlex
import sys


def configuration(build):
    values = {}
    for line in (build / "ffbuild/config.mak").read_text().splitlines():
        key, _, value = line.partition("=")
        if key in ("FFMPEG_CONFIGURATION", "CC", "CFLAGS"):
            values[key] = value
    return values


def options(value):
    return [flag.partition("=")[0] if flag.startswith(("--extra-cflags=", "--extra-ldflags=", "--cc="))
            else flag for flag in shlex.split(value)]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cache", type=Path)
    parser.add_argument("archive", type=Path)
    parser.add_argument("mode", choices=("stock", "vive"))
    parser.add_argument("cc")
    parser.add_argument("jobs", type=int)
    parser.add_argument("revision")
    parser.add_argument("--native-c", type=Path)
    args = parser.parse_args()
    sources = args.cache / "sources"
    callbacks = sources / "callbacks"
    target = args.cache / "sdk"
    sys.path.insert(0, str(callbacks / "ports/ffmpeg/upstream"))
    import media_build

    role = "hybrid" if args.mode == "vive" else "stock"
    original = json.loads((sources / "historical-config.json").read_text())["ffmpeg_config"][role]
    flags = [f"--cc={args.cc}" if value.startswith("--cc=") else
             value.replace("$CALLBACKS", str(target / "link")).replace("$CALLBACK_SOURCE", str(callbacks))
             for value in shlex.split(original["FFMPEG_CONFIGURATION"])]
    run = media_build.run

    def release_command(*command, **kwargs):
        if Path(command[0]).name == "configure":
            return run(command[0], *flags, **kwargs)
        return run(*command, **kwargs)

    media_build.run = release_command
    receipt = media_build.build(Namespace(out=target, archive=args.archive, profile="builtin", mode=args.mode,
                                         cc=args.cc, jobs=args.jobs, native_c=args.native_c, vive_revision=args.revision))
    receipt["configuration"] = configuration(target / args.mode)
    (args.cache / ("sdk-" + args.mode + ".json")).write_text(json.dumps(receipt, indent=2) + "\n")


if __name__ == "__main__":
    main()
