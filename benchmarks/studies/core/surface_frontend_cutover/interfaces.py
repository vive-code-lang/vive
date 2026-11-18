"""Compare interface diagnostics and import costs on identical inputs."""
import argparse
import json
import statistics
import subprocess
import tempfile
import time
from pathlib import Path


def call_graph(count, directory):
    graph = directory / str(count)
    graph.mkdir()
    (graph / "base.vive").write_text("fn add(x:word) -> y:word\n  return x +% 1\n")
    imports = []
    for i in range(count):
        name = f"leaf{i}"
        imports.append(f"import {name}.vive\n")
        (graph / f"{name}.vive").write_text(f"import base.vive\nfn {name}(x:word) -> y:word\n  y = add(x)?\n")
    caller = graph / "caller.vive"
    caller.write_text("".join(imports) + "fn start(x:word) -> y:word\n  y = leaf0(x)?\n")
    return caller


def private_scope(count, directory):
    provider = directory / f"provider{count}.vive"
    provider.write_text("fn add(x:word) -> y:word = x +% 1\n" + "".join(
        f"private fn id{i}(x:word) -> y:word = x\n" for i in range(count)))
    caller = directory / f"caller{count}.vive"
    caller.write_text(f"import {provider.name}\nfn start(x:word) -> out:word\n  out = x\n"
                      + "  out = add(out)?\n" * count)
    return caller


def cases(sources, directory, stage):
    ffmpeg = sources / "ports/ffmpeg"
    if stage == "check":
        yield "private import", ffmpeg / "avfilter/graph_driver/callbacks.vive", 1
        loan = directory / "loan.vive"
        loan.write_text("""places: word
private fn overwrite(edit n)
  n = 1
fn invalid(edit n, src) -> dst
  loan = &src
  ref.word dst loan
  loan = &n
  overwrite(edit n)
  ref.word dst loan
""")
        yield "conflicting edit", loan, 1
    yield "AAC", ffmpeg / "aac/encoder/twoloop/search.vive", 0
    yield "Vorbis", ffmpeg / "vorbis/parser.vive", 0
    yield "B-tree", sources / "core/std/btree.vive", 0
    for n in (16, 64, 256):
        yield f"{n} imports", call_graph(n, directory), 0
    if stage == "load":
        for n in (128, 512, 1024):
            yield f"{n} private helpers", private_scope(n, directory), 0


def compare(programs, stage, path, status, pairs):
    results = {name: {"ns": []} for name in programs}
    for i in range(pairs + 1):
        order = reversed(programs) if i % 2 else programs
        for name in order:
            args = ["check", path] if stage == "check" else ["--load", path, "5"]
            start = time.perf_counter_ns()
            proc = subprocess.run([programs[name], *args], capture_output=True, text=True)
            ns = time.perf_counter_ns() - start
            if proc.returncode != status:
                raise RuntimeError(f"{path} with {name} exited {proc.returncode}\n{proc.stderr}")
            result = results[name]
            if stage == "load":
                batch = json.loads(proc.stdout)
                ns = statistics.median(batch["samples_ns"])
                result["lines"] = batch["lines"]
            else:
                result["response"] = (proc.stderr or proc.stdout).strip()
            if i:
                result["ns"].append(ns)
    for result in results.values():
        result["ms"] = statistics.median(result["ns"]) / 1e6
    return results


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stage", choices=["check", "load"], help="fresh vive check or in-process surfaceFrontendClock --load")
    parser.add_argument("previous", type=Path)
    parser.add_argument("candidate", type=Path)
    parser.add_argument("sources", type=Path, help="frozen inputs from 979bca5249")
    parser.add_argument("--pairs", type=int, default=12)
    args = parser.parse_args()
    programs = {"previous": args.previous.resolve(), "candidate": args.candidate.resolve()}
    with tempfile.TemporaryDirectory() as tmp:
        results = {}
        for label, path, status in cases(args.sources.resolve(), Path(tmp), args.stage):
            results[label] = compare(programs, args.stage, path, status, args.pairs)
    print(json.dumps(results, indent=2))


if __name__ == "__main__":
    main()
