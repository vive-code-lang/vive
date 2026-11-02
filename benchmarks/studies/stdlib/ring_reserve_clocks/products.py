"""Link the original in-region clocks from the source-built reserve actors."""
import fcntl
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(ROOT))
from benchmarks.studies.stdlib.ring_reserve_counts.prepare import FIXTURE, prepare
from benchmarks.studies.stdlib.ring_reserve_counts.run import OPS, digest

KINDS = ("word", "owner")
LAYOUTS = ("clock-first", "clock-padded")
HISTORICAL = ("checked", "geometric", "previous", "rust")
OBSERVER = HERE.parent / "map_mutation/source/fresh-elapsed.py"


def link(args, stage, out):
    marked, meter, binding = prepare(args, stage)
    fixture = args.cache / "sources" / stage / FIXTURE
    meter.cc = args.cc
    os.environ["RUSTC"] = str(args.rustc)
    roles = HISTORICAL if stage in ("exact", "sparse") else ("checked", "rust")
    shutil.copytree(marked / "refusal", out / "refusal")
    linked = []
    for kind in KINDS:
        group = out / kind
        group.mkdir()
        spacer = group / "spacing.S"
        spacer.write_text('.text\n.p2align 4\n.fill 32,1,0x90\n.section .note.GNU-stack,"",@progbits\n')
        subprocess.run([args.cc, "-c", spacer, "-o", group / "spacing.o"], check=True)
        for role in roles:
            sub = group / role
            sub.mkdir()
            exact = role in ("checked", "rust") or (role == "previous" and stage == "sparse")
            flags = [] if exact else ["-DGEOMETRIC"]
            subprocess.run([args.cc, *meter.flags, "-std=c11", "-DRING_CLOCK", *flags, "-c",
                            fixture / "cost.c", "-o", sub / "clock.o"], check=True)
            if role == "rust":
                obj = meter.compile_rust(sub, kind, True)
                libraries = ["-ldl", "-lm", "-lpthread"]
            else:
                obj = marked / kind / role / "timed.o"
                libraries = []
            for layout in LAYOUTS:
                padding = [group / "spacing.o"] if layout == "clock-padded" else []
                exe = sub / layout
                subprocess.run([args.cc, sub / "clock.o", *padding, obj, *libraries, "-o", exe], check=True)
                address, size = meter.position(exe)
                linked.append(dict(payload=kind, role=role, layout=layout, address=address, size=size,
                                   modulo_64=address % 64))
        (group / "digests.json").write_text(json.dumps({f"{n}/{i}": digest(n, op)
            for n in (16, 4096, 65536) for i, op in enumerate(OPS)}) + "\n")
    (out / "build.json").write_text(json.dumps(dict(stage=stage, source=binding, linked=linked), indent=2) + "\n")


def programs(args, stage):
    if args.products:
        return args.products / stage
    dest = args.cache / "reserve-clocks" / stage
    dest.parent.mkdir(parents=True, exist_ok=True)
    with (dest.parent / (stage + ".lock")).open("a") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        if not (dest / "build.json").exists():
            with tempfile.TemporaryDirectory(dir=dest.parent) as work:
                product = Path(work) / stage
                product.mkdir()
                link(args, stage, product)
                product.rename(dest)
    return dest
