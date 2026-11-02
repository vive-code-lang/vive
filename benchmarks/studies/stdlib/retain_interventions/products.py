"""Build the original generated workers and independent Rust and C++ clients."""
from functools import cache
import gzip
import json
from pathlib import Path
import re
import subprocess

from benchmarks.studies.stdlib.stable_retain import prepare
from benchmarks.toolchain_sources import issuer_lock


HERE = Path(__file__).resolve().parent
GRIDS = ("storage-before", "storage-after", "advance", "both", "resident-walk", "prefix", "deferred")


@cache
def graphs():
    with gzip.open(HERE / "source-graphs.json.gz", "rt") as source:
        data = json.load(source)
    data["git_blobs"] = prepare.read("source-graphs")["git_blobs"] | data["git_blobs"]
    data["issuers"] = prepare.read("issuer-patches") | data["issuers"]
    return data


def compiler(args, revision):
    given = args.issuers.get(revision)
    target = given or args.cache / "issuers" / revision / "core"
    if (target / ".lake/build/bin/nativeC").is_file():
        return target
    with issuer_lock(args.cache / "issuers" / revision):
        if not (target / ".lake/build/bin/nativeC").is_file():
            target = prepare.stage_issuer(args.repo, args.cache / "issuers" / revision, revision, graphs()["issuers"])
            subprocess.run([args.lake, "build", "nativeC", "vive"], cwd=target, check=True)
    return target


def product(args, selection, arm):
    role = graphs()["roles"][selection]
    revision = {"before": prepare.BEFORE, "after": prepare.AFTER}.get(arm, role["issuer"])
    build = arm if arm in ("before", "after") else "historical"
    core = compiler(args, revision)
    spec = graphs()["sources"][role["source"]]
    root = prepare.build_source_products(args, "ordered-retain-" + selection, build, spec, graphs()["git_blobs"],
                                         revision, core, unified=build == "after")
    language = arm if arm in ("cpp", "rust") else "vive"
    return root, root / language / "clock-first"


def worker_bodies(unit):
    pattern = r"^static inline bool (vv_p_\d+)\([^\n]*\) \{.*?^\}"
    return {match.group(1): match.group() for match in re.finditer(pattern, unit, re.M | re.S)}


def direct_projection(body, field):
    if field == "input":
        return (body.replace("  vv_type_9 s2;\n", "").replace("s2 = (*a0).f0; ", "")
                .replace("(*a0).f0 = s2; ", "").replace("&s2", "&((*a0).f0)"))
    return (body.replace("  vv_type_11 s3;\n", "").replace("(*a1).f0 = s3; ", "")
            .replace("&s3", "&((*a1).f0)"))


def interventions(args, requested, full):
    before, _ = product(args, "storage-before", "historical")
    after, _ = product(args, "storage-after", "historical")
    old = (before / "vive/set-profiled.c").read_text()
    new = (after / "vive/set-profiled.c").read_text()
    left, right = worker_bodies(old), worker_bodies(new)
    changed = [name for name in left if left[name] != right[name]]
    alternatives = {"base": [], "all": changed} | {name: [name] for name in changed}
    alternatives |= {"omit-" + name: [other for other in changed if other != name] for name in changed}
    if args.directions:
        labels = requested or ["base", "direct-input", "direct-output", "vv_p_25"]
    else:
        labels = requested or (list(alternatives) if full else ["base", "all", "vv_p_25"])
    projections = {label: direct_projection(left["vv_p_25"], field)
                   for label, field in (("direct-input", "input"), ("direct-output", "output"))}
    alternatives |= {name: ["vv_p_25"] for name in projections}
    root = args.cache / "ordered-retain-workers"
    runtime = compiler(args, graphs()["roles"]["storage-before"]["issuer"]) / "runtime"
    products = {}
    for label in labels:
        choices = alternatives[label]
        path = root / label
        exe = path / "clock-first"
        with issuer_lock(path):
            if not exe.is_file():
                path.mkdir(parents=True, exist_ok=True)
                text = old
                for worker in choices:
                    text = text.replace(left[worker], projections.get(label, right[worker]))
                source, obj = path / "set.c", path / "set.o"
                source.write_text(text)
                subprocess.run([args.cc, "-O3", "-march=x86-64-v3", "-std=c11", "-I", runtime, "-c", source, "-o", obj], check=True)
                subprocess.run([args.cxx, "-O3", "-march=x86-64-v3", before / "clock.o", before / "vive/map.o", obj,
                                "-lm", "-ldl", "-pthread", "-o", exe], check=True)
        products[label] = (exe, choices)
    return changed, products
