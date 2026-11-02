"""Run the original boxed natural ordering, explicit policy and Rust marked callers."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import gzip
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import time

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[3]
sys.path.insert(0,str(ROOT))
sys.path.insert(0,str(HERE/"source"))
from grade import check_order, image
from benchmarks.studies.stdlib import source_marks as marks
from benchmarks.studies.stdlib.public_core import git_files, run, value_compiler
from benchmarks.studies.stdlib.typed_rank_clock.prepare import stage as typed_rank_source

SHIPPING={"before":"b5df8260c36f9208b1617c1a51c9fc84aace0bed","after":"c6014b6e7f871be52ec9aa92c9cd40fdcb63eabd"}
FIELDS=("n","cut","side","shape","operation","rank")
DEFAULT="c79-natural-native-costs"
EXPLICIT={5:2,6:0,7:1}


def compiler(args, name, recipe):
    if name in SHIPPING:
        return value_compiler(args.repo,SHIPPING[name],args.cache,args.lake,getattr(args,name+"_core"),("nativeC",))
    if recipe["sdk"]=="typed-rank":
        core=args.typed_rank_core or typed_rank_source(args.repo,args.cache/"typed-rank-source")/"normal/core"
    else:
        core=args.c79_core or args.cache/"c79-issuer/core"
        if not (core/"lakefile.toml").is_file() and not (core/".lake/build/bin/nativeC").is_file():
            spec=json.loads((HERE/"source/issuer.json").read_text())
            git_files(args.repo,spec["base"],spec["paths"],core.parent)
            marks.apply(core.parent,HERE/"source/c79-issuer.patch")
    if not (core/".lake/build/bin/nativeC").is_file():run([args.lake,"build","nativeC"],cwd=core)
    return core.resolve()


def shipping_units(args, name, recipe, root, core):
    revision = SHIPPING[name]
    fixture = Path("core/bench/slice-bound-sort")
    paths = ["core/std", str(fixture / "owners.vive")]
    current = marks.source(args.repo, {"base": revision, "files": paths, "patch": None},
                           root / "current", HERE / "source")
    held = marks.source(args.repo, recipe, root / "held", HERE / "source")
    native = core / ".lake/build/bin/nativeC"
    declared = (HERE / "source/measured.vive").read_text()
    admissions = {}
    for label, tree in (("current", current), ("held", held)):
        entry = tree / fixture / "declared.vive"
        entry.parent.mkdir(parents=True, exist_ok=True)
        entry.write_text(("import storage\n" if name == "before" else "") + declared)
        if label == "held" and name == "after":
            for source in (tree / "core/std").rglob("*.vive"):
                source.write_text(source.read_text().replace("import storage\n", ""))
        trial = subprocess.run([native, "export", entry, "natural_residents", "vive_natural",
                                "--trust-foreign-module", entry], capture_output=True, text=True)
        admissions[label] = dict(accepted=trial.returncode == 0, diagnostic=trial.stderr.strip())

    entry = current / fixture / "observed.vive"
    source = (current / fixture / "owners.vive").read_text()
    phase = next(line for line in source.splitlines() if " c sort_owner_phase " in line)
    seen = next(line for line in declared.splitlines() if " c natural_read_id " in line)
    source = source.replace(phase, phase + "\n" + seen, 1)
    drop = source.index("  drop payload", source.index("private proc drain_residents"))
    source = source[:drop] + "  call seen_id id -> recorded recorded\nrecorded:\n" + source[drop:]
    if name == "before" and "import storage\n" not in source:
        source = "import storage\n" + source
    entry.write_text(source)
    procedures = (("sort_residents", "vive_unstable"), ("stable_residents", "vive_stable"),
                  ("select_residents", "vive_select"))
    units = []
    for procedure, symbol in procedures:
        unit = root / (symbol + ".c")
        unit.write_text(run([native, "export", entry, procedure, symbol, "--trust-foreign-module", entry]))
        units.append(unit)
    return [*units, HERE / "explicit.c"], dict(current_source=revision, declared_admissions=admissions,
            explicit_procedures=[procedure for procedure, _ in procedures], original_C_equal=None)


def build(args, name, recipes):
    root=args.cache/"products"/name
    manifest=root/"build.json"
    if manifest.exists():return json.loads(manifest.read_text())
    root.mkdir(parents=True,exist_ok=True)
    if name=="cpp":
        obj=root/"meter.o"
        run([args.cc,"-O3","-DRUST_METER","-c",HERE/"source/natural_meter.c","-o",obj])
        exe=root/"cpp"
        run([args.cxx,"-std=c++20","-O3","-march=x86-64-v3",HERE/"baseline.cpp",obj,"-o",exe])
        result={"cpp":str(exe)}
    else:
        recipe=recipes[DEFAULT] if name in SHIPPING else recipes[name]
        core = compiler(args, name, recipe)
        if name in SHIPPING:
            units, evidence = shipping_units(args, name, recipe, root, core)
        else:
            sources = marks.source(args.repo, recipe, root / "source", HERE / "source")
            fixture = sources / "core/bench/slice-bound-sort"
            fixture.mkdir(parents=True, exist_ok=True)
            entry = fixture / "measured.vive"
            entry.write_text((HERE / "source/measured.vive").read_text())
            unit = root / "unit.c"
            unit.write_text(run([core / ".lake/build/bin/nativeC", "export", entry, "natural_residents",
                                 "vive_natural", "--trust-foreign-module", entry]))
            matched = unit.read_bytes() == gzip.decompress((HERE / "source/original-unit.c.gz").read_bytes())
            if not matched:
                raise ValueError((name, "complete original C differs"))
            units = [unit]
            evidence = dict(issued_bytes=unit.stat().st_size, original_C_equal=matched)
        meter=HERE/"source/natural_meter.c"
        exe=root/"vive"
        run([args.cc,"-O3","-march=x86-64-v3","-std=c11","-I",core/"runtime",*units,meter,"-o",exe])
        rust_meter=root/"rust-meter.o"
        run([args.cc,"-O3","-DRUST_METER","-c",meter,"-o",rust_meter])
        c78=name=="natural-slice-marked"
        stock_src=root/("stock.rs" if c78 else "owner_stock.rs")
        shutil.copyfile(HERE/"source"/("c78_stock.rs" if c78 else "owner_stock.rs"),stock_src)
        shutil.copyfile(HERE/"source/order_inputs.rs",root/"order_inputs.rs")
        stock=root/"stock"
        run([args.rustc,"--edition=2021","-O","-Ctarget-cpu=x86-64-v3",*([] if c78 else ["--cfg","natural_meter"]),
             "-Clinker="+args.cc,"-Clink-arg="+str(rust_meter),stock_src,"-o",stock])
        result = dict(vive=str(exe), rust=str(stock), **evidence)
    manifest.write_text(json.dumps(result,indent=2)+"\n")
    return result


def invocation(actor, product, case):
    n,cut,side,shape,operation,rank=case
    if actor=="rust":return [product["rust"],"natural"],(" ".join(map(str,case))+"\n").encode()
    if actor=="cpp":return [product["cpp"],*map(str,case)],None
    mode=EXPLICIT[operation] if actor.endswith("explicit") else operation
    return [product["vive"],*map(str,(n,cut,side,shape,mode,rank))],None


def grade(actor, case, data, accepted=True):
    result, *ids = map(int, data.split())
    check_order(case, ids, accepted)
    if actor in ("cpp", "rust"):
        expected = int(accepted)
    else:
        expected = image(8 if accepted else 7, ids)
    if result != expected:
        raise ValueError((actor, case, result, expected))
    return result, ids


def measure(args, history, recipes, raw):
    stages = ["shipping"] if args.shipping else (args.stages or (list(history) if args.full else [DEFAULT]))
    subjects, jobs, refusals, unavailable = {}, [], [], []
    for stage in stages:
        original = history[DEFAULT if args.shipping else stage]
        rows = original["rows"]
        if args.case is not None:
            indices = [args.case]
        elif args.full:
            indices = range(len(rows))
        else:
            indices = [i for i, row in enumerate(rows)
                       if row["n"] == 257 and row["shape"] == 4 and row["operation"] in (5, 7)]
        allowed = (("before-declared", "before-explicit", "after-declared", "after-explicit", "cpp", "rust")
                   if args.shipping else ("declared", "explicit", "rust"))
        actors = {}
        for actor in args.roles or allowed:
            if actor not in allowed:
                raise ValueError((stage, actor))
            name = stage
            if args.shipping:
                name = "after" if actor == "rust" else actor.split("-")[0]
            if name not in subjects:
                subjects[name] = build(args, name, recipes)
            product = subjects[name]
            if args.shipping and actor.endswith("declared"):
                unavailable.append(dict(actor=actor, attempts=product["declared_admissions"]))
                continue
            actors[actor] = product
            for case in ((17, 18, 0, 2, 5, 0), (17, 17, 0, 2, 7, 17)):
                argv, tape = invocation(actor, product, case)
                result, ids = grade(actor, case, marks.ordinary(argv, tape), False)
                refusals.append(dict(stage=stage, actor=actor, case=case, result=result, restored_ids=ids))
        for index in indices:
            row = rows[index]
            case = tuple(row[key] for key in FIELDS)
            frames = {}
            for actor, product in actors.items():
                argv, tape = invocation(actor, product, case)
                _, frames[actor] = grade(actor, case, marks.ordinary(argv, tape))
                role = "rust" if actor == "cpp" else actor.rsplit("-", 1)[-1]
                jobs.append((stage, actor, index, case, row, argv, tape, original["program_name_bytes"][role]))
            checked = [ids for role, ids in frames.items() if role not in ("cpp", "rust")]
            if any(ids != checked[0] for ids in checked[1:]):
                raise ValueError((stage, case, "checked positions"))
            if case[4] == 5 and len({tuple(ids) for ids in frames.values()}) > 1:
                raise ValueError((stage, case, "stable positions"))

    def measured(job):
        stage, actor, index, case, row, argv, tape, _ = job
        data, count = marks.observe(argv, tape, raw / stage, f"{index}-{actor}")
        result, ids = grade(actor, case, data)
        original = None if args.shipping else row["Ir"][actor]
        return dict(stage=stage, actor=actor, index=index, **dict(zip(FIELDS, case)), output_ids=len(ids),
                    result=result, Ir=count, original_Ir=original,
                    original_match=count == original if original is not None else None)

    names = [(argv, size) for _, _, _, _, _, argv, _, size in jobs]
    with marks.recorded_names(names), ThreadPoolExecutor(max_workers=args.jobs) as workers:
        observations = list(workers.map(measured, jobs))
    return dict(subjects=subjects, ordinary_frames=len(jobs), marked_children=len(observations),
                refused_inputs=refusals, unavailable_declared_roles=unavailable, rows=observations)


def main():
    start=time.monotonic();history=marks.load(HERE/"history.json.gz");recipes=marks.load(HERE/"source/revisions.json.gz")
    p=argparse.ArgumentParser(description=__doc__);marks.arguments(p,HERE)
    p.add_argument("--stages",choices=history,nargs="+");p.add_argument("--roles",nargs="+")
    p.add_argument("--typed-rank-core",type=Path);p.add_argument("--c79-core",type=Path)
    args=p.parse_args();args.cache=args.cache.resolve()
    report=dict(original_frames=sum(len(s["rows"]) for s in history.values()),original_marks=sum(len(r["Ir"]) for s in history.values() for r in s["rows"]),
                original_complete_words=sum(r["output_words"]*len(r["Ir"]) for s in history.values() for r in s["rows"]),
                mode="shipping" if args.shipping else "historical")
    if args.regrade:
        report["recorded_rows"] = marks.retained_rows(history)
    if not args.regrade:
        args.rustc=marks.rust_188(args.rustc)
        if args.cpu is not None:os.sched_setaffinity(0,{args.cpu})
        with tempfile.TemporaryDirectory(prefix="vive-natural-order-") as temp:
            report.update(measure(args,history,recipes,args.raw or Path(temp)))
    report["wall_seconds"]=time.monotonic()-start;marks.output(report,args.out)


if __name__=="__main__":main()
