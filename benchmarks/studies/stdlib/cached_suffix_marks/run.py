"""Measure the original stable cached-key suffix operation across eight source treatments."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import time

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(ROOT))
from benchmarks.studies.stdlib import source_marks as marks
from benchmarks.studies.stdlib.cached_key_sort import products
from benchmarks.studies.stdlib.cached_key_locality.run import product as locality_product
from benchmarks.studies.stdlib.owning_sort import issue_words

FIXTURE = products.FIXTURE
SHIPPING = ("before", "after", "rust", "cpp")
DEFAULT = ("shared-cached-cost", "word-radix-cost")


def build(args, name, revisions):
    target = args.cache / "marked-products" / name
    manifest = target / "product.json"
    if manifest.is_file():
        return json.loads(manifest.read_text())
    target.mkdir(parents=True, exist_ok=True)
    issued = target / "provider"
    if name == "cpp":
        data = locality_product(args, "cpp")
    else:
        if name in ("before", "after"):
            archive, env, checks = products.provider(args, name, "current", issued)
            files = [FIXTURE + "/" + f for f in ("stable_meter.rs", "select_meter.c", "order_inputs.rs")]
            products.git_files(args.repo, products.INDIRECT, files, target / "driver")
            fixture = target / "driver" / FIXTURE
        else:
            recipe = revisions[name]
            sources = marks.source(args.repo, recipe, target / "source", HERE / "source")
            fixture = sources / FIXTURE
            core = products.sdk(args, recipe["sdk"])
            provider = issue_words(core, fixture, sources / "core/std", issued, args.cc)
            archive = provider.archive
            env = {**os.environ, "VIVE_HOST_OWNED_API": str(provider.rust_api)}
            original = marks.load(HERE / "source/original-providers.json.gz")[name]
            anchors = marks.load(products.HERE / "original-providers.json.gz")
            expected = {**anchors[original["anchor"]]["units"], **original["changed"]}
            matched = [p.name for p in provider.units if p.read_text() == expected[p.name]]
            if len(matched) != len(expected):
                raise ValueError((name, "original issued C differs", sorted(set(expected) - set(matched))))
            checks = dict(client_source=recipe["source"], issued_provider_source=recipe["issued_provider_source"],
                          public_compiler=recipe["compiler"], original_C_matches=matched,
                          geometry=provider.geometry, units={p.name:p.stat().st_size for p in provider.units})
            for label, program in (("original_client", fixture / "host_client.rs"),
                                   ("owner_refusals", products.HERE / "refused.rs")):
                exe = target / label
                products.command([args.rustc, "--edition=2024", "-O", "-Clinker="+args.cc, program, "-L",
                                  "native="+str(issued), "-l", "static=vive_host_owned", "-o", exe], env)
                checks[label] = products.command([exe])
        meter = target / "meter.o"
        products.command([args.cc, "-O3", "-c", fixture / "select_meter.c", "-o", meter])
        exe = target / "client"
        products.command([args.rustc, "--edition=2024", "-O", "-Ctarget-cpu=x86-64-v3", "-Clinker="+args.cc,
                          fixture / "stable_meter.rs", "-L", "native="+str(archive.parent), "-l", "static=vive_host_owned",
                          "-Clink-arg="+str(meter), "-o", exe], env)
        data = dict(client=str(exe), checks=checks)
    manifest.write_text(json.dumps(data, indent=2)+"\n")
    return data


def measure(args, history, revisions, raw):
    jobs = []
    subjects = {}
    stages = ["shipping"] if args.shipping else (args.stages or (list(history) if args.full else DEFAULT))
    for stage in stages:
        rows = history[DEFAULT[0] if args.shipping else stage]["rows"]
        cases = [args.case] if args.case is not None else (range(len(rows)) if args.full else
                [next(i for i,r in enumerate(rows) if r["n"]==4096 and r["cut"]==2048 and r["reverse"]==1)])
        roles = args.roles or (SHIPPING if args.shipping else ("vive","rust"))
        for role in roles:
            if role not in (SHIPPING if args.shipping else ("vive","rust")):
                raise ValueError((stage, role))
            name = ("after" if role=="rust" else role) if args.shipping else stage
            if name not in subjects:
                subjects[name] = build(args, name, revisions)
            for index in cases:
                row = rows[index]
                actor = "vive" if role in ("before","after","vive") else role
                argv = [subjects[name]["client"], actor, *map(str,(row["n"],row["cut"],row["shape"],row["reverse"])), "cached"]
                expected = row["digest"]
                if int(marks.ordinary(argv)) != expected:
                    raise ValueError((stage, role, index, "ordinary digest"))
                jobs.append((stage,role,index,row,argv))
    def measured(job):
        stage,role,index,row,argv = job
        data,count = marks.observe(argv,None,raw/stage,f"{index}-{role}")
        if int(data) != row["digest"]:
            raise ValueError((stage,role,index,"marked digest"))
        original = None if args.shipping else row["Ir"][role]
        return dict(stage=stage,actor=role,index=index,n=row["n"],cut=row["cut"],shape=row["shape"],reverse=row["reverse"],
                    digest=int(data),Ir=count,original_Ir=original,original_match=count==original if original else None)
    names = [(argv, history[DEFAULT[0] if args.shipping else stage]["program_name_bytes"]["vive"])
             for stage, role, index, row, argv in jobs]
    with marks.recorded_names(names), ThreadPoolExecutor(max_workers=args.jobs) as workers:
        observations = list(workers.map(measured, jobs))
    return dict(subjects=subjects,ordinary_frames=len(jobs),marked_children=len(observations),rows=observations)


def main():
    started=time.monotonic()
    history=marks.load(HERE/"history.json.gz")
    revisions=marks.load(HERE/"source/revisions.json.gz")
    p=argparse.ArgumentParser(description=__doc__)
    marks.arguments(p,HERE)
    p.add_argument("--old-core",type=Path)
    p.add_argument("--public-core",type=Path)
    p.add_argument("--stages",choices=history,nargs="+")
    p.add_argument("--roles",nargs="+",choices=("vive",*SHIPPING))
    args=p.parse_args()
    args.cache=args.cache.resolve()
    report=dict(original_stages=len(history),original_marks=sum(len(r["Ir"]) for s in history.values() for r in s["rows"]),
                original_frames=sum(len(s["rows"]) for s in history.values()),mode="shipping" if args.shipping else "historical")
    if args.regrade:
        report["recorded_rows"] = marks.retained_rows(history)
    if not args.regrade:
        args.rustc=marks.rust_188(args.rustc)
        if args.cpu is not None:os.sched_setaffinity(0,{args.cpu})
        with tempfile.TemporaryDirectory(prefix="vive-cached-suffix-") as temp:
            report.update(measure(args,history,revisions,args.raw or Path(temp)))
    report["wall_seconds"]=time.monotonic()-started
    marks.output(report,args.out)


if __name__=="__main__":
    main()
