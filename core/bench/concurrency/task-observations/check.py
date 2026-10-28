# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import argparse
import json
from pathlib import Path
import subprocess
import tempfile

from admission import HERE, admission


def check(core, cc, sanitize, ndebug, output):
    bin_dir = core / ".lake/build/bin"
    library = HERE / "scope.vive"
    client = HERE / "client.vive"
    sources = admission(bin_dir / "vive")
    (output / "admission.json").write_text(json.dumps(sources, indent=2) + "\n")
    for name, entry, symbol, grants in [
        ("exercise", "exercise", "vive_exercise", [library, client]),
        ("empty", "empty_group", "vive_empty", [library]),
        ("collection", "collection_order", "vive_collection", [library, client]),
        ("reuse", "reuse", "vive_reuse", [library, client]),
    ]:
        command = [bin_dir / "nativeC", "export", client, entry, symbol]
        for omitted in grants:
            args = [x for g in grants if g != omitted for x in ("--trust-foreign-module", g)]
            p = subprocess.run(command + args, capture_output=True, text=True)
            assert p.returncode == 1 and not p.stdout and "requires host trust" in p.stderr
        args = [x for g in grants for x in ("--trust-foreign-module", g)]
        source = subprocess.run(command + args, check=True, capture_output=True).stdout
        (output / f"{name}.c").write_bytes(source)
    flags = ["-O1", "-g", "-fsanitize=address,undefined", "-fno-sanitize-recover=all",
             "-fno-omit-frame-pointer", "-fno-pie", "-no-pie"] if sanitize else ["-O3", "-flto"]
    if ndebug:
        flags.append("-DNDEBUG")
    units = [output / (name + ".c") for name in ("exercise", "empty", "collection", "reuse")]
    link = [cc, "-std=c11", *flags, "-pthread", "-I", core / "runtime",
            "-include", HERE / "allocator.h", *units]
    binary = output / "host"
    subprocess.run([*link, HERE / "host.c", "-o", binary], check=True)
    run = subprocess.run([binary], check=True, capture_output=True, text=True, timeout=45)
    (output / "native.tsv").write_text(run.stdout)
    rows = [s.split() for s in run.stdout.splitlines()]
    assert [int(r[0]) for r in rows] == [0]*16 + [1, 2, 3, 4] + [5]*16 + [6]*16
    children = [(int(g), int(k), int(tid)) for r in rows for g, k, tid in
                (item.split("/") for item in r[11:])]
    assert len(children) == 145 and len({tid for _, _, tid in children}) == 145
    probe = output / "join_refusal"
    subprocess.run([*link, HERE / "join_refusal.c", "-Wl,--wrap=pthread_join", "-o", probe], check=True)
    retries = []
    for position in (1, 2):
        run = subprocess.run([probe, str(position)], check=True, capture_output=True, text=True, timeout=45)
        row = run.stdout.split()
        assert len(row) == 5 and list(map(int, row[2:])) == [position, 3, 2]
        assert [v.rsplit("/", 1)[0] for v in row[:2]] == ["0/0", "0/1"]
        retries.append(run.stdout)
    (output / "join-refusal.tsv").write_text("".join(retries))
    print(f"{len(sources)} paired source checks, 7 missing-grant refusals, "
          f"{len(rows)} native histories, {len(children)} joined workers, 2 join refusals retried")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--core", type=Path, default=HERE.parents[2])
    parser.add_argument("--cc", default="cc")
    parser.add_argument("--sanitize", action="store_true")
    parser.add_argument("--ndebug", action="store_true")
    parser.add_argument("--output", type=Path)
    options = parser.parse_args()
    if options.output:
        options.output.mkdir(parents=True, exist_ok=True)
        check(options.core.resolve(), options.cc, options.sanitize, options.ndebug, options.output.resolve())
    else:
        with tempfile.TemporaryDirectory() as d:
            check(options.core.resolve(), options.cc, options.sanitize, options.ndebug, Path(d))
