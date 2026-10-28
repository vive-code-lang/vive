# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import argparse
from collections import Counter
import json
from pathlib import Path
import subprocess
import tempfile

from admission import HERE, admission


def check(core, cc, sanitize, ndebug, out):
    cli = core / ".lake/build/bin"
    evidence = admission(cli / "vive")
    (out / "admission.json").write_text(json.dumps(evidence, indent=2) + "\n")
    library, client = HERE / "files.vive", HERE / "client.vive"
    units = []
    refused = 0
    for proc in ["pair", "absence", "rejected_spawn", "reuse", "joined_unobserved"]:
        grants = [library, client] if proc in ["pair","absence","joined_unobserved"] else [library]
        args = [cli / "nativeC", "export", client, proc, "vive_" + proc]
        for omitted in grants:
            request = args + [flag for g in grants if g != omitted for flag in ("--trust-foreign-module", g)]
            p = subprocess.run(request, capture_output=True, text=True)
            assert p.returncode == 1 and not p.stdout and "requires host trust" in p.stderr
            refused += 1
        src = out / (proc + ".c")
        with src.open("wb") as f:
            subprocess.run(args + [flag for g in grants for flag in ("--trust-foreign-module", g)],
                           check=True, stdout=f)
        units.append(src)
    flags = (["-O1", "-g", "-fsanitize=address,undefined", "-fno-sanitize-recover=all",
              "-fno-omit-frame-pointer", "-fno-pie", "-no-pie"] if sanitize else ["-O3","-flto"])
    if ndebug:
        flags.append("-DNDEBUG")
    binary = out / "host"
    subprocess.run([cc, "-std=c11", *flags, "-pthread", "-I", core / "runtime", "-include",
                    HERE / "provider.h", *units, HERE / "host.c", "-o", binary], check=True)
    ids = set()
    files = 0
    for suffix, extra in [("native", []), ("zero", ["fd-zero"])]:
        p = subprocess.run([binary, *extra], check=True, capture_output=True, text=True, timeout=45)
        (out / (suffix + ".tsv")).write_text(p.stdout)
        rows = [line.split() for line in p.stdout.splitlines()]
        assert len(rows) == (1 if extra else 53)
        for row in rows:
            events = row[16:]
            workers = [e for e in events if e.startswith("W")]
            assert len(workers) == int(row[5]) == int(row[6])
            assert Counter(e[1:] for e in workers) == Counter(e[1:] for e in events if e[0] == "J")
            for worker in workers:
                tid = int(worker.split("/")[-1])
                assert tid not in ids
                ids.add(tid)
            life = {kind: Counter(e[1:] for e in events if e[0] == kind) for kind in "FTC"}
            assert life["F"] == life["T"] == life["C"] and sum(life["F"].values()) == int(row[7])
            for key, count in life["F"].items():
                assert count == 1 and events.index("F"+key) < events.index("T"+key) < events.index("C"+key)
                if int(row[0]) in [0,1,6,7]:
                    assert events.index("T"+key) < events.index("E1") < events.index("I"+key) < events.index("C"+key)
                if row[0] == "7":
                    assert events.index("J"+workers[0][1:]) < events.index("U"+key) < events.index("T"+key)
            if extra:
                assert any(key.startswith("0/") for key in life["F"])
            files += sum(life["F"].values())
    assert len(ids) == 120 and files == 118
    print(f"{len(evidence)} paired admissions, {refused} missing grants, 54 native histories, "
          f"{len(ids)} joined workers, {files} real files transferred and closed")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--core", type=Path, default=HERE.parents[2])
    parser.add_argument("--cc", default="cc")
    parser.add_argument("--sanitize", action="store_true")
    parser.add_argument("--ndebug", action="store_true")
    parser.add_argument("--output", type=Path)
    opts = parser.parse_args()
    if opts.output:
        opts.output.mkdir(parents=True, exist_ok=True)
        check(opts.core.resolve(), opts.cc, opts.sanitize, opts.ndebug, opts.output.resolve())
    else:
        with tempfile.TemporaryDirectory() as td:
            check(opts.core.resolve(), opts.cc, opts.sanitize, opts.ndebug, Path(td))
