"""Measure the original owned-record rank selection on Linux x86-64."""
import argparse
import csv
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from build import bindings, compile_products, metadata, qualify
from history import recount
from prepare import REPO, SOURCE, stage


def cpu_pair(cpu, sibling):
    mask = sorted(os.sched_getaffinity(0))
    cpu = mask[0] if cpu is None else cpu
    info = Path(f"/sys/devices/system/cpu/cpu{cpu}/topology/thread_siblings_list").read_text().strip()
    siblings = set()
    for entry in info.split(","):
        ends = list(map(int, entry.split("-")))
        siblings.update(range(ends[0], ends[-1] + 1))
    others = sorted(siblings - {cpu})
    if cpu not in mask or not others or (sibling is not None and sibling not in others):
        raise ValueError(f"CPU {cpu} has siblings {others} and the available mask is {mask}")
    return cpu, others[0] if sibling is None else sibling


def measure(args):
    protocol = metadata()
    products = args.products or compile_products(args)
    work = args.out or Path(tempfile.mkdtemp(prefix="vive-typed-rank-clock-"))
    work.mkdir(parents=True, exist_ok=True)
    folder = work / "bindings"
    folder.mkdir(exist_ok=True)
    binding = bindings(products.resolve(), folder, protocol)
    controls = qualify(binding, folder)
    (work / "controls.json").write_text(json.dumps(controls) + "\n")
    if not (args.full or args.all_cells):
        selected = {("n4096-shape2-cut4096-rank2048", "normal", "driver-first"),
                    ("n4096-shape2-cut4096-rank2048", "rust", "adapter-first"),
                    ("n4096-shape4-cut2048-rank1024", "normal", "driver-first")}
        binding["cases"] = [c for c in binding["cases"] if tuple(c[1:]) in selected]
    (folder / "products.json").write_text(json.dumps(binding, indent=2) + "\n")
    cpu, sibling = cpu_pair(args.cpu, args.sibling)
    target, cycles = (160_000_000, 4) if args.full else (8_000_000, 1)
    environment = {**os.environ, "VIVE_RANK_TARGET_NS": str(target), "VIVE_RANK_ORDER_CYCLES": str(cycles)}
    subprocess.run(["taskset", "-c", str(cpu), sys.executable, SOURCE / "elapsed.py", work, folder,
                    str(cpu), str(sibling)], env=environment, check=True, stdout=sys.stderr)
    samples = work / "samples"
    return {"mode": "original schedule" if args.full else "bounded all cells" if args.all_cells else "bounded",
            "products": "supplied" if args.products else "public source", "controls": len(controls),
            "qualification": json.loads((samples / "qualification.json").read_bytes()),
            "rows": list(csv.DictReader((samples / "paired.tsv").read_text().splitlines(), delimiter="\t")),
            "raw": str(samples)}


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--repo", type=Path, default=REPO)
    p.add_argument("--cache", type=Path, default=REPO / ".research-cache/typed-rank-clock")
    p.add_argument("--stage-only", action="store_true")
    p.add_argument("--history", action="store_true")
    group = p.add_mutually_exclusive_group()
    group.add_argument("--full", action="store_true", help="All 16 cells, eight paired blocks, 160 ms calibration")
    group.add_argument("--all-cells", action="store_true", help="All 16 cells with bounded calibration and two blocks")
    p.add_argument("--products", type=Path, help="Directory containing the six original linked subjects")
    p.add_argument("--cpu", type=int)
    p.add_argument("--sibling", type=int)
    p.add_argument("--lake", default=os.getenv("LAKE", "lake"))
    p.add_argument("--cc", default=os.getenv("CC", shutil.which("clang-18") or "clang"))
    p.add_argument("--rustc", default=os.getenv("RUSTC"))
    p.add_argument("--out", type=Path, help="New directory for physical child, pair and grade records")
    p.add_argument("--output", type=Path, help="Write the compact JSON report here")
    args = p.parse_args()
    args.repo, args.cache = args.repo.resolve(), args.cache.resolve()
    if args.history:
        result = recount()
    elif args.stage_only:
        result = {"mode": "public source", "source": str(stage(args.repo, args.cache))}
    else:
        result = measure(args)
    data = json.dumps(result, indent=2) + "\n"
    if args.output:
        args.output.write_text(data)
    print(data, end="")


if __name__ == "__main__":
    main()
