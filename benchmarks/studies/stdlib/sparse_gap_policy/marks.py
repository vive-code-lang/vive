"""Count a single exported sparse-gap lifecycle or the recorded capacity loop."""
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import subprocess

from products import MASK, capacity_digest, digest


def inclusive(profile, symbol):
    lines = profile.read_text().splitlines()
    edges = [(int(lines[i+1].split()[0][6:]), int(lines[i+2].split()[-1]))
             for i, line in enumerate(lines[:-2])
             if line == "cfn=" + symbol and lines[i+1].startswith("calls=")]
    if len(edges) != 1 or edges[0][0] != 1:
        raise ValueError((profile, symbol, edges))
    pid = next(int(line[5:]) for line in lines if line.startswith("pid: "))
    return edges[0][1], pid


def capacity_rows(history, full):
    rows = [dict(actor=key.split("/")[0], growth=int(key.split("/")[1]), original_ir=ir)
            for key, ir in history["capacity_ir"].items()]
    return rows if full else [r for r in rows if (r["actor"], r["growth"]) in
                              (("base", 0), ("split", 0), ("dispatch", 1))]


def registered_rows(history, full):
    rows = sorted(history["registered_marks"], key=lambda r: r["pid"])
    if full:
        return rows
    names = ("dense-base-words.cg", "width-one-sparse-split-owners.cg", "one-cpp_sized.cg")
    selected = [r for r in rows if Path(r["record"]).name in names]
    if len(selected) != len(names):
        raise ValueError(("bounded physical profiles", [r["record"] for r in selected]))
    return selected


def controls(rows):
    """Add independent Rust and extent-bearing C++ on each observed physical input."""
    seen, extra = set(), []
    sized = {tuple(r["frame"]) for r in rows if r["symbol"] == "cpp_sized"}
    for row in rows:
        kind = "words" if row["symbol"].endswith("words") else "owners"
        key = (kind, tuple(row["frame"]))
        if key in seen:
            continue
        seen.add(key)
        extra.append(dict(actor="rust-"+kind, symbol="rust_"+kind, frame=row["frame"]))
        if kind == "owners" and key[1] not in sized:
            extra.append(dict(actor="cpp_sized", symbol="cpp_sized", frame=row["frame"]))
    return extra


def marked(args, study, history, products, work):
    capacity = study == "capacity"
    rows = capacity_rows(history, args.full) if capacity else registered_rows(history, args.full)
    jobs = []
    if args.held:
        jobs.extend(("retained", r) for r in rows)
    if "historical" in args.cohorts:
        jobs.extend(("historical", r) for r in rows)
    if "shipping" in args.cohorts:
        for row in rows:
            if capacity or row["symbol"].startswith("vive_"):
                jobs.extend((stage, row) for stage in ("before", "after"))
            else:
                jobs.append(("control", row))
        if not capacity:
            jobs.extend(("control", r) for r in controls(rows))
    work.mkdir(exist_ok=True, parents=True)

    def measure(job):
        index, (stage, row) = job
        role = row["actor"]
        held = stage == "retained"
        root = args.held if held else products["after" if stage == "control" else stage]
        if capacity:
            growth, symbol = row["growth"], "vive_gap_loop"
            expected = capacity_digest(65536, growth)
            if held:
                folder = "dispatch-guard" if role in ("dispatch", "adaptive") else "guard"
                program, frame = root / folder / role, [65536, growth, 1]
            else:
                program, frame = root / role / "capacity", [65536, growth, 1]
            original = row["original_ir"]
        else:
            symbol = row["symbol"]
            frame = row["frame"]
            kind = "words" if symbol.endswith("words") else "owners"
            expected = digest(kind, *frame[:4]) * frame[4] & MASK
            if held:
                folder = "owned-layout" if role in ("cpp_sized", "cpp_optional_sized") else "products"
                program = root / folder / role
            elif role in ("cpp_sized", "cpp_optional_sized"):
                kind_program = "owners" if role == "cpp_sized" else "optional"
                program = root / "sized" / (kind_program + "-driver-first")
            else:
                program = root / role.rsplit("-", 1)[0] / (kind + "-driver-first")
            original = row.get("inclusive_ir")
        profile = work / f"{index:04d}-{stage}-{role}.cg"
        command = ["valgrind", "--quiet", "--tool=callgrind", "--compress-strings=no",
                   "--compress-pos=no", "--callgrind-out-file="+str(profile), str(program), *map(str, frame)]
        result = subprocess.run(command, capture_output=True, text=True, check=True)
        fields = result.stdout.split()
        value = int(fields[0])
        timing = {}
        if capacity:
            timing = {"stdout_clock": int(fields[1]), "stderr_clock": int(result.stderr.strip())}
            if any(v <= 0 for v in timing.values()):
                raise ValueError((program, timing))
        elif result.stderr:
            raise ValueError((program, result.stderr))
        if value != expected:
            raise ValueError((program, frame, result.stdout, expected))
        ir, pid = inclusive(profile, symbol)
        return dict(stage=stage, actor=role, frame=frame, symbol=symbol, guest_ir=ir, digest=value,
                    pid=pid, argv=command, original_ir=original, original_record=row.get("record"),
                    original_driver_clocks=timing)

    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        results = list(pool.map(measure, enumerate(jobs)))
    return dict(rows=results, original_fields=len(rows), jobs=args.jobs)
