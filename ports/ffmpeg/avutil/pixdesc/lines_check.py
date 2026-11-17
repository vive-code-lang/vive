"""Compare actual FFmpeg image-line APIs on every descriptor and on custom layouts."""
import argparse
import json
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from upstream.avclient import client_link


def probe(build, work):
    cmd = client_link(build)
    cmd[cmd.index("ffprobe_g")] = str(work / "probe")
    cmd[1:1] = ["-O2", "-std=c11", "-I.", "-Isrc", str(HERE / "lines_probe.c")]
    subprocess.run(cmd, cwd=build, check=True)


def grade(stock, candidate, work):
    work.mkdir(parents=True, exist_ok=True)
    summaries = []
    for name, build in (("stock", stock), ("candidate", candidate)):
        out = work / name
        out.mkdir(exist_ok=True)
        probe(build, out)
        with (out / "changes.bin").open("wb") as result:
            run = subprocess.run([out / "probe"], stdout=result, stderr=subprocess.PIPE,
                                 text=True, check=True)
        summaries.append(json.loads(run.stderr))
    if summaries[0] != summaries[1]:
        raise ValueError(f"different descriptor coverage: {summaries}")
    def record(stream):
        length = stream.read(2)
        if len(length) != 2:
            raise EOFError("missing public observation")
        n = int.from_bytes(length, "little")
        data = stream.read(n)
        if len(data) != n:
            raise EOFError("truncated public observation")
        return data
    with (work / "stock/changes.bin").open("rb") as original, (work / "candidate/changes.bin").open("rb") as selected:
        for case in range(summaries[0]["calls"]):
            a, b = record(original), record(selected)
            if a != b:
                subprocess.run([work / "stock/probe", str(case)], stdout=subprocess.DEVNULL, check=True)
                raise ValueError(f"case {case}: stock {a.hex()}, candidate {b.hex()}")
        if original.read(1) or selected.read(1):
            raise ValueError("additional public observations")
    result = {**summaries[0], "difference_count": 0}
    (work / "lines.json").write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(result))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("candidate", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    grade(args.stock.resolve(), args.candidate.resolve(), args.output.resolve())
