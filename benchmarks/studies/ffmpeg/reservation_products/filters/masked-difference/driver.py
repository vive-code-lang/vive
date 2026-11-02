"""Measure the historical two-input difference filter inside process_frame."""
from dataclasses import replace
from pathlib import Path
import sys

from . import frozen
from model import Job
from reservation_products.filters import common, registered
from reservation_products.filters.marked_jobs import counters

HERE = Path(__file__).resolve().parent
MARKED = HERE.parent / "marked.py"


def build(study, args):
    registered.build(study, args)
    clamp = replace(study, manifest=study.manifest | {"registered": study.manifest["clamp_registration"]})
    registered.build(clamp, args)
    for label in ("before", "after"):
        core = args.tools.get(label + "-core")
        for kind, source, role in (("threshold", study, label), ("clamp", clamp, "clamp-" + label)):
            for origin in common.ORIGINS:
                if not frozen.requested(args, origin, role):
                    continue
                if core is None:
                    if args.arm:
                        raise ValueError(f"pass --tool {label}-core=PATH for the {role} registered product")
                    continue
                frozen.build(study, args, source, kind, origin, role, core)


def jobs(study, products, work):
    result = []
    roles = [name for name in study.manifest["registered"]["actors"] if name != "inverse"]
    for origin in common.ORIGINS:
        for width, height in ((31, 17), (320, 180)):
            for fmt in ("gray", "gray16le"):
                for mode, cutoff, negative, held in ((0, 17, 3, 1), (1, 31, 0, 0)):
                    name = f"{origin}-{fmt}-{width}x{height}-mode{mode}-held{held}"
                    if not common.requested(products, name):
                        continue
                    files = {role: work / (name + "-" + role + ".pixels") for role in roles}
                    args = [fmt, mode, cutoff, negative, held, width, "plain", 0]
                    exe = {role: study.exe(products, origin + "-" + role) for role in roles}
                    proof = {role: ["env", f"HEIGHT={height}", f"WIRE={files[role]}", exe[role], *args]
                             for role in roles}
                    clocks = {role: ["env", f"HEIGHT={height}", "WIRE=/dev/null", sys.executable,
                                     MARKED, "function=process_frame", exe[role], *args] for role in roles}
                    result.append(Job(name, clocks, Path.read_bytes, width * height, "output pixels",
                                      inner_timer=counters, qualification=proof, output_files=files))
    return result
