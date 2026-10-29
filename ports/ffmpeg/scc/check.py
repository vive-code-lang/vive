"""Compare registered Scenarist input and output on a built stock/Vive FFmpeg pair."""
import argparse
import json
from pathlib import Path
import re
import shlex
import subprocess

HERE = Path(__file__).resolve().parent


def command(args, *, cwd=None, data=None):
    return subprocess.run(args, cwd=cwd, input=data, capture_output=True, check=True)


def compile_clients(build, directory):
    source = (build / "src").resolve(strict=True)
    # Observe the actual private fields from this FFmpeg revision's SCCContext.
    mux = (source / "libavformat/sccenc.c").read_text()
    start = mux.index("typedef struct SCCContext {")
    end = mux.index("} SCCContext;", start) + len("} SCCContext;")
    (directory / "scc_native_layout.h").write_text(mux[start:end] + "\n")
    recipe = command(["make", "-sn", "-W", "fftools/ffprobe.o", "V=1", "ffprobe_g"], cwd=build)
    driver = shlex.split(next(line for line in recipe.stdout.decode().splitlines()
                              if " -o ffprobe_g " in line and " -lavformat" in line))
    clients = {}
    for name, wrappers in (("input", ("avformat_new_stream", "ff_subtitles_queue_insert")), ("mux", ())):
        program = directory / name
        argv = [*driver[:driver.index("-o")], "-I.", f"-I{source}", f"-I{directory}",
                HERE / "tests" / f"{name}.c", "-o", program,
                *(f"-Wl,--wrap={symbol}" for symbol in wrappers), *driver[driver.index("-lavdevice"):]]
        command(argv, cwd=build)
        clients[name] = program
    return clients


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--stock", type=Path, required=True, help="FFmpeg stock build directory")
    parser.add_argument("--vive", type=Path, required=True, help="FFmpeg Vive build directory")
    parser.add_argument("--samples", type=Path, required=True, help="FATE sample root containing sub/witch.scc")
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    root = args.out.resolve()
    root.mkdir(parents=True, exist_ok=True)
    film = args.samples.resolve() / "sub/witch.scc"
    data = film.read_bytes()
    sample = root / "split.scc"
    sample.write_bytes(b"Scenarist_SCC V1.0\r\n\r\n00:00:00:00\t9420 94ae 94f2\r\n"
                       b"00:00:01:15\t9420 942f 942c\r\n")
    short = root / "short.scc"
    short.write_bytes(b"Scenarist_SCC V1.0\r\n\r\n00:00:01:02\r\n")
    tools, paths = {}, {}
    for arm, supplied in (("stock", args.stock), ("vive", args.vive)):
        build = supplied.resolve()
        directory = root / arm
        directory.mkdir(exist_ok=True)
        tools[arm] = {name: build / name for name in ("ffmpeg", "ffprobe")}
        tools[arm].update(compile_clients(build, directory))
        paths[arm] = str(build)
        for name in ("sub-scc", "sub-scc-remux"):
            fate = command(["make", "-j1", f"SAMPLES={args.samples.resolve()}", f"fate-{name}"], cwd=build)
            (directory / (name + ".log")).write_bytes(fate.stdout + fate.stderr)
            report = (build / "tests/data/fate" / (name + ".rep")).read_text()
            if report != name + ":0::\n":
                raise ValueError((arm, name, report))

    cases = {}
    def compare(label, name, operands, stdin=None):
        result = {}
        for arm, programs in tools.items():
            proc = command([programs[name], *operands], data=stdin)
            for suffix, raw in ((".out", proc.stdout), (".err", proc.stderr)):
                (root / arm / (label + suffix)).write_bytes(raw)
            stderr = re.sub(rb" @ 0x[0-9a-fA-F]+", b" @ <address>", proc.stderr)
            result[arm] = (proc.stdout, stderr)
        if result["stock"] != result["vive"]:
            raise ValueError(label)
        cases[label] = len(result["stock"][0])
        return result["stock"][0]

    for route, operand, stdin in (("file", film, None), ("stdin", "pipe:0", data)):
        compare("packets-" + route, "ffprobe",
                ["-v", "error", "-f", "scc", "-i", operand, "-show_packets", "-show_streams",
                 "-show_data", "-of", "json"], stdin)
        for output in ("scc", "rcwt"):
            compare(f"{route}-{output}", "ffmpeg",
                    ["-nostdin", "-v", "error", "-bitexact", "-i", operand, "-map", "0", "-c", "copy",
                     "-f", output, "pipe:1"], stdin)
    for path, mode, fail in ((film, "probe", "none"), (film, "force", "none"), (film, "force", "stream"),
                             (film, "force", "insert1"), (film, "force", "insert2"),
                             (sample, "format", "none"), (short, "format", "none")):
        raw = compare(f"{path.stem}-{mode}-{fail}", "input", [path, mode, fail, "default"])
        if path == film and mode == "force":
            expected = b"retained-after-close" if fail == "none" else b"open -12"
            if expected not in raw:
                raise ValueError((mode, fail))
    for size, failure, direct, mode, seeded in ((1, 0, 1, "registered", 0), (1, 0, 1, "registered", 1),
                                               (1, 1, 0, "public", 1), (64, 3, 0, "registered", 1)):
        values = list(map(str, (size, failure, direct, mode, seeded)))
        compare("mux-" + "-".join(values), "mux", values)
    fixture = HERE / "tests/empty-captions.scc"
    expected = (HERE / "tests/empty-captions.ass").read_bytes()
    header = {}
    for route, operand, stdin in (("file", fixture, None), ("stdin", "pipe:0", fixture.read_bytes())):
        result = command([tools["vive"]["ffmpeg"], "-nostdin", "-v", "error", "-bitexact", "-f", "scc",
                          "-i", operand, "-c:s", "ass", "-bitexact", "-f", "ass", "pipe:1"], data=stdin)
        (root / "vive" / f"empty-captions-{route}.out").write_bytes(result.stdout)
        if result.stdout != expected:
            raise ValueError(f"decoded ASS header differs on {route}")
        header[route] = len(result.stdout)

    (root / "qualification.json").write_text(json.dumps({"builds": paths, "film": str(film),
        "original_fate": ["fate-sub-scc", "fate-sub-scc-remux"], "cases": cases, "decoded_header_bytes": header}, indent=2) + "\n")
    print(f"{len(cases)} matching packet, transport and muxer callback cases; {len(header)} decoded-header transports")


if __name__ == "__main__":
    main()
