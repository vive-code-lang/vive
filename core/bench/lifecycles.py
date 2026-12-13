"""Shared correctness, allocation and timing driver for owning container workloads."""
import argparse
import csv
from datetime import datetime, timezone
import itertools
import json
import os
from pathlib import Path
import shutil
import subprocess

from bench.algorithms.measure import SIZES, build, invoke, measure, run


def verify(out, bins, here, cases, oracle, payload_count, apps=('vive','rust','cpp')):
    with (out/'allocations.tsv').open('w') as f:
        w = csv.writer(f, delimiter='\t', lineterminator='\n')
        w.writerow(('case','n','mode','app','allocations','frees','resizes','size16','digest','malloc','calloc','initial_realloc'))
        for kind, mode in cases:
            for n in (0,1,2,4,16,32,*SIZES):
                if n <= 32:
                    result = json.loads(run(bins/'nativeC','reference',here/f'{kind}.vive',f'{kind}_run',
                                            str(n),str(mode),'--fuel','5000000').stdout)
                    assert result == {'status':'ok','result':oracle(kind,n,mode)}, (kind,n,mode,result)
                for app in apps:
                    invoke(out,kind,n,mode,app,oracle=oracle)
                    if n not in SIZES:
                        continue
                    _,counts = invoke(out,kind,n,mode,app,audit=True,oracle=oracle)
                    malloc,calloc,initial,frees,resizes,size16 = map(int,counts.split())
                    assert malloc+calloc+initial == frees, (kind,n,mode,app,counts)
                    expected = payload_count(kind,n)
                    if expected is not None:
                        assert size16 == expected, (kind,n,mode,app,counts)
                    w.writerow((kind,n,mode,app,malloc+calloc+initial,frees,resizes,size16,
                                oracle(kind,n,mode),malloc,calloc,initial))


def run_lifecycles(doc, here, kinds, oracle, payload_count, modes=(0,1)):
    cases = tuple(itertools.product(kinds,modes))
    parser = argparse.ArgumentParser(description=doc)
    parser.add_argument('--out',type=Path,required=True)
    parser.add_argument('--cpu',type=int)
    parser.add_argument('--target-ms',type=int,help='calibrate common repeat counts against the fastest arm')
    parser.add_argument('--previous',type=Path,help='output directory of a previous benchmark to run as a fourth arm')
    parser.add_argument('--source-revision', required=True)
    args = parser.parse_args()
    out = args.out.resolve()
    out.mkdir(parents=True,exist_ok=True)
    bins = here.parents[1]/'.lake/build/bin'
    started = datetime.now(timezone.utc).isoformat()
    env = build(out,bins,here,kinds)
    verify(out,bins,here,cases,oracle,payload_count)
    print('Reference, Vive, Rust, C++ and separate allocation audits agree.',flush=True)
    apps = ('vive','rust','cpp')
    if args.previous:
        previous = args.previous.resolve()
        env['previous_revision'] = json.loads((previous/'environment.json').read_text())['source_revision']
        for kind in kinds:
            shutil.copy2(previous/f'{kind}-vive',out/f'{kind}-previous')
        apps += ('previous',)
    if args.cpu is not None:
        model = next(line.split(':',1)[1].strip() for line in
                     Path('/proc/cpuinfo').read_text().splitlines() if line.startswith('model name'))
        env.update(cpu=args.cpu,cpu_model=model,blocks=24)
        if args.target_ms is None: env['repeats']=4
        else: env['target_ms']=args.target_ms
        measure(out,args.cpu,cases,oracle,repeats=4,apps=apps,target_ms=args.target_ms)
    env.update(source_revision=args.source_revision,run_start_utc=started,
               run_end_utc=datetime.now(timezone.utc).isoformat())
    (out/'environment.json').write_text(json.dumps(env,indent=2)+'\n')


def build_previous(out, previous_core, source, kind, flags, arm="previous"):
    symbol = f"vive_{kind}"
    unit = out / f"{arm}.c"
    unit.write_bytes(subprocess.check_output(
        [previous_core / ".lake/build/bin/nativeC", "export", source, f"{kind}_run", symbol],
        env={**os.environ, "VIVE_LIBRARY_ROOT": str(previous_core.resolve().parent)}))
    cc = os.environ.get("CC", "clang")
    obj = out / f"{arm}.o"
    run(cc, *flags, "-std=c11", "-DVIVE_OBSERVE=0", "-I", previous_core / "runtime", "-c", unit, "-o", obj)
    for suffix in ("", "-audit"):
        audit = [out / "audit.o"] if suffix else []
        run(cc, out / f"{kind}-vive{suffix}-clock.o", *audit, obj, "-pthread", "-lm", "-ldl",
            "-o", out / f"{kind}-{arm}{suffix}")


def compare_lifecycles(args, core, workloads, digest, payload_count, comparison="previous"):
    out = args.out.resolve()
    bins = core / ".lake/build/bin"
    started = datetime.now(timezone.utc).isoformat()
    cases, rows = [], []
    arms = ("vive", "rust", "cpp", comparison)
    for kind, source, controls, modes, previous_source in workloads:
        sub = out / kind
        sub.mkdir(parents=True, exist_ok=True)
        env = build(sub, bins, source, (kind,), controls=controls)
        build_previous(sub, args.previous_core.resolve(), previous_source, kind, env["c_flags"], comparison)
        cohort = [(kind, mode) for mode in modes]
        verify(sub, bins, source, cohort, digest, payload_count, apps=arms)
        with (sub / "allocations.tsv").open() as f:
            rows.extend(csv.DictReader(f, delimiter="\t"))
        for app in arms:
            name = f"{kind}-{app}"
            shutil.copy2(sub / name, out / name)
        cases.extend(cohort)
    with (out / "allocations.tsv").open("w") as f:
        writer = csv.DictWriter(f, rows[0].keys(), delimiter="\t", lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)
    print(f"{len(rows)} allocation audits and all reference/native digests passed.", flush=True)
    if args.cpu is not None:
        model = next(line.split(":", 1)[1].strip() for line in Path("/proc/cpuinfo").read_text().splitlines()
                     if line.startswith("model name"))
        env.update(cpu=args.cpu, cpu_model=model, blocks=24)
        if args.target_ms is None:
            env["repeats"] = 4
        else:
            env["target_ms"] = args.target_ms
        measure(out, args.cpu, cases, digest, repeats=4, apps=arms, target_ms=args.target_ms)
    env[f"{comparison}_revision"] = args.previous_revision
    env.update(source_revision=args.source_revision,
               run_start_utc=started, run_end_utc=datetime.now(timezone.utc).isoformat())
    (out / "environment.json").write_text(json.dumps(env, indent=2) + "\n")


def comparison_args(description):
    parser = argparse.ArgumentParser(description=description)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--previous-core", type=Path, required=True)
    parser.add_argument("--previous-revision", required=True)
    parser.add_argument("--source-revision", required=True)
    parser.add_argument("--cpu", type=int)
    parser.add_argument("--target-ms", type=int, help="calibrate a common count for each case and retain all timings")
    return parser.parse_args()
