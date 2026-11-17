"""Compare public RALF packet decoding with known PCM and pinned FFmpeg."""
import argparse
import json
from pathlib import Path
import struct
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from upstream.avclient import client_link
from ralf.fixtures import cases


def client(build, out):
    target = out / "ralf-client"
    with tempfile.TemporaryDirectory(dir=out) as staging:
        fresh = Path(staging) / target.name
        command = client_link(build)
        command[command.index("ffprobe_g")] = fresh
        command[1:1] = ["-std=c11", "-I", build, "-I", (build / "src").resolve(), HERE / "client.c"]
        subprocess.run(command, cwd=build, check=True)
        fresh.replace(target)
    return target


def plan(case):
    data = bytearray(struct.pack("<I", len(case.extra)) + case.extra)
    for packet in case.packets:
        if packet == "flush":
            data.extend(struct.pack("<I", 0xffffffff))
        elif packet == "drain":
            data.extend(struct.pack("<I", 0xfffffffe))
        else:
            data.extend(struct.pack("<I", len(packet)))
            data.extend(packet)
    return data


def exercise(name, program, case, out):
    prefix = out / (case.name + "-" + name)
    path = prefix.with_suffix(".pcm")
    proc = subprocess.run([program, path], input=plan(case), capture_output=True, check=True)
    prefix.with_suffix(".trace").write_bytes(proc.stdout)
    prefix.with_suffix(".stderr").write_bytes(proc.stderr)
    trace = proc.stdout.decode().splitlines()
    expect = b"".join(case.frames + case.frames[:1])
    raw = path.read_bytes()
    assert (int(trace[0].split()[1]) == 0) == case.opens, (case.name, trace[0])
    assert len([s for s in trace if s.startswith("frame ")]) == len(case.frames), (case.name, trace)
    assert raw == expect, (case.name, len(raw), len(expect),
                           next((i for i, (a, b) in enumerate(zip(raw, expect)) if a != b), None))
    return proc.stdout, proc.stderr, len(raw)


def fate(build, samples, out):
    """Run the release's actual fate-ralf command with private output paths."""
    work = out / "fate"
    (work / "tests/data/fate").mkdir(parents=True, exist_ok=True)
    subprocess.run(["make", "tests/base64"], cwd=build, check=True)
    for name in ("ffmpeg", "tests/base64"):
        exe = work / name
        if exe.is_symlink():
            exe.unlink()
        exe.symlink_to(build / name)
    suite = build / "src/tests"
    sample = samples / "lossless-audio/luckynight-partial.rmvb"
    command = "md5 -i " + str(sample) + " -vn -f s16le -af aresample"
    subprocess.run([suite / "fate-run.sh", "fate-ralf", samples, "", work, command,
                    "diff", suite / "ref/fate/ralf"], cwd=work, check=True)
    return (work / "tests/data/fate/ralf.rep").read_text().strip()


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--stock", type=Path, required=True, help="configured pinned FFmpeg build")
    p.add_argument("--candidate", type=Path, help="configured build containing the Surface registration")
    p.add_argument("--samples", type=Path, help="run the upstream RALF FATE case")
    p.add_argument("--out", type=Path, required=True)
    args = p.parse_args()
    builds = {"stock": args.stock.resolve()}
    if args.candidate:
        builds["candidate"] = args.candidate.resolve()
    out = args.out.resolve()
    programs = {}
    for name, build in builds.items():
        directory = out / name
        directory.mkdir(parents=True, exist_ok=True)
        programs[name] = client(build, directory)
    rows = []
    for case in cases((builds["stock"] / "src").resolve()):
        traces = {name: exercise(name, program, case, out) for name, program in programs.items()}
        assert all(result == traces["stock"] for result in traces.values()), case.name
        trace, messages, size = traces["stock"]
        rows.append(dict(case=case.name, frames=len(case.frames), pcm_bytes=sum(map(len, case.frames)),
                         retained_bytes=size - sum(map(len, case.frames)),
                         events=trace.decode().splitlines(), messages=messages.decode().splitlines()))
    results = dict(cases=rows, builds={k: str(v) for k, v in builds.items()})
    if args.samples:
        results["fate-ralf"] = {name: fate(build, args.samples.resolve(), out / name)
                                for name, build in builds.items()}
    (out / "result.json").write_text(json.dumps(results, indent=2) + "\n")
    print(f"{len(rows)} public decoder cases, {sum(r['frames'] for r in rows)} expected PCM frames")


if __name__ == "__main__":
    main()
