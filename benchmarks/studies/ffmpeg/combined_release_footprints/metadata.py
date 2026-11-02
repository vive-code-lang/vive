"""Measure the link-size contribution of FFmpeg's embedded configure command."""
import argparse
import json
import os
from pathlib import Path
import re
import shlex
import shutil
import subprocess
import tempfile


def command(argv, cwd=None, env=None):
    return subprocess.check_output(argv, cwd=cwd, env=env, text=True)


def configuration(program):
    lines = command([program, "-version"]).splitlines()
    return next(line.partition("configuration: ")[2] for line in lines if line.startswith("configuration: "))


def link_commands(sdk, tools, env):
    dry = command(["make", "-s", "-j1", "-n", "V=1", "-W", "libavutil/libavutil.a", *tools], sdk, env)
    outputs = {*tools, *(name + "_g" for name in tools)}
    commands = []
    for line in dry.splitlines():
        words = shlex.split(line)
        if "-o" in words and words[words.index("-o") + 1] in outputs:
            commands.append(words)
    return commands


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sdk", type=Path, required=True)
    parser.add_argument("--configuration", type=Path, required=True, help="The configuration line from a matched ffmpeg -version.")
    parser.add_argument("--work", type=Path, required=True)
    parser.add_argument("--jobs", type=int, default=4)
    parser.add_argument("--linked-application", type=Path, nargs=2, metavar=("SOURCE", "PROGRAM"),
                        help="Reissue the original registered Vive application against these same held libraries.")
    args = parser.parse_args()
    sdk = args.sdk.resolve()
    args.work.mkdir(parents=True, exist_ok=True)
    tools = ["ffmpeg", "ffprobe", "ffplay"]
    before = configuration(sdk / "ffmpeg")
    after = args.configuration.read_text().strip().removeprefix("configuration: ")
    units = sorted(path.relative_to(sdk) for path in sdk.rglob("*.o") if before.encode() in path.read_bytes())
    env = dict(os.environ)
    env.pop("MAKEFLAGS", None)
    env.pop("MFLAGS", None)
    commands = link_commands(sdk, tools, env)
    with tempfile.TemporaryDirectory(dir=args.work) as scratch:
        root = Path(scratch)
        copy = root / sdk.name
        subprocess.run(["cp", "-a", "--reflink=auto", sdk, copy], check=True)
        for path in sdk.parent.iterdir():
            if path.is_dir() and path.name != sdk.name:
                (root / path.name).symlink_to(path.resolve(), target_is_directory=True)
        header = copy / "config.h"
        text = header.read_text()
        updated, count = re.subn(r"^#define FFMPEG_CONFIGURATION .*$",
                                 lambda _: "#define FFMPEG_CONFIGURATION " + json.dumps(after),
                                 text, flags=re.MULTILINE)
        if count != 1 or not units:
            raise ValueError("The SDK's generated configuration and consuming objects could not be identified.")
        header.write_text(updated)
        subprocess.run(["make", "-s", "-j" + str(args.jobs), *map(str, units)], cwd=copy, env=env, check=True)
        libraries = sorted({unit.parts[0] for unit in units if unit.parts[0].startswith("lib")})
        for library in libraries:
            members = [str(unit) for unit in units if unit.parts[0] == library]
            subprocess.run(["ar", "rcs", str(Path(library) / (library + ".a")), *members], cwd=copy, check=True)
        for argv in commands:
            subprocess.run(argv, cwd=copy, env=env, check=True)
        images = {}
        for name in tools:
            original, changed = sdk / name, copy / name
            if configuration(changed) != after:
                raise ValueError(f"{name} did not link the replacement configuration string.")
            roster = command([original, "-hide_banner", "-formats"])
            if command([changed, "-hide_banner", "-formats"]) != roster:
                raise ValueError(f"{name} changed its format registration.")
            images[name] = {"before_bytes": original.stat().st_size, "after_bytes": changed.stat().st_size,
                            "format_roster_lines": len(roster.splitlines())}
            shutil.copy2(changed, args.work / (name + ".metadata-control"))
        if args.linked_application:
            from products import build_application
            source, original = (path.resolve() for path in args.linked_application)
            native = source / "core/.lake/build/bin/nativeC"
            changed = build_application(source, args.work / "registered", native, copy, "registered")
            images["registered"] = {"before_bytes": original.stat().st_size, "after_bytes": changed.stat().st_size}
        result = {"original_configuration_bytes": len(before.encode()), "replacement_configuration_bytes": len(after.encode()),
                  "recompiled_objects": [str(unit) for unit in units], "images": images}
        (args.work / "report.json").write_text(json.dumps(result, indent=2) + "\n")
        print(json.dumps(result, separators=(",", ":")))


if __name__ == "__main__":
    main()

