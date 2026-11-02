"""Run a retained Xatu hash-table treatment and regrade its original process records."""
import argparse
import gzip
import importlib.machinery
import importlib.util
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
from unittest.mock import patch

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
from prepare import ROOT, cache_lock
from products import REGION, SET, TRIALS, prepare_products, python_env, sources

PICKS = {
    "sparse-bulk": {("map_word",65536,1),("map_owner",65536,3)},
    "occupied-search": {("map_word",65536,1),("map_owner",65536,3)},
    "bitmap-clear": {("set_word",4096,1),("set_word",65536,1),("set_owner",65536,1)},
    "word-three": {("map_word",65536,1),("set_word",65536,3)},
    "word-four": {("map_word",65536,1),("set_word",65536,3)},
    "owner-operations": {("ordered",4096,0),("mixed",65536,1)},
    "word-phases": {("word",65536,0),("word",65536,1),("word",65536,4)},
}


def module(path):
    core = next(p for p in path.parents if p.name == "core")
    namespace = importlib.machinery.PathFinder.find_spec("bench",[str(core)])
    sys.modules["bench"] = importlib.util.module_from_spec(namespace)
    sys.path.insert(0,str(path.parent))
    spec = importlib.util.spec_from_file_location("xatu_"+path.stem,path)
    result = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(result)
    return result


def history_files(trial, cache):
    target = cache/"history"/trial
    if target.is_dir():
        return target
    target.parent.mkdir(parents=True,exist_ok=True)
    bundle = json.loads(gzip.decompress((HERE/"history"/(trial+".json.gz")).read_bytes()))
    with tempfile.TemporaryDirectory(dir=target.parent) as tmp:
        directory = Path(tmp)/"records"
        for name, text in bundle["files"].items():
            path = directory/name
            path.parent.mkdir(parents=True,exist_ok=True)
            data = text.encode()
            path.write_bytes(gzip.compress(data,mtime=0) if name.endswith(".gz") else data)
        (directory/"origin.json").write_text(json.dumps(bundle["origin"],indent=2)+"\n")
        directory.rename(target)
    return target


def script_json(script, argv):
    return json.loads(subprocess.check_output([sys.executable,"-S",script,*argv],
                                               env=python_env(os.environ,script),text=True))


def replay_tables(family, op, raw):
    if family == "clear":
        script, args = op/"core/bench/sparse-bulk-clear/replay.py", [raw]
    elif family == "owner":
        script, args = op/SET/"operations.py", ["replay",raw]
    else:
        script, args = op/SET/"word-operations/measure_phases.py", ["replay",raw]
    return script_json(script,args)


def historical(trial, op, raw):
    family = TRIALS[trial][0]
    if family == "word":
        expected = json.loads((raw/"grade.json").read_bytes())
        with tempfile.TemporaryDirectory() as tmp:
            replay = Path(tmp)/"records"
            shutil.copytree(raw,replay)
            counts = script_json(HERE/"word_operators"/trial/"review_clock.py",[replay])
            assert json.loads((replay/"grade.json").read_bytes()) == expected
        result = counts
    else:
        result = replay_tables(family,op,raw)
    return {"trial":trial,"mode":"original records","origin":json.loads((raw/"origin.json").read_bytes()),
            "qualification":result}


def word_programs(trial, roots, out):
    roles = TRIALS[trial][2]
    if trial == "word-three":
        arms = {"vive":(roots[roles[0]],"vive"),"rust":(roots[roles[0]],"rust")}
    else:
        arms = {"original":(roots[roles[0]],"vive"),"bulk":(roots[roles[1]],"vive"),
                "rust":(roots[roles[0]],"rust")}
    arms["cpp"] = roots["cpp"],"cpp"
    for kind in ("map_word","set_word"):
        for layout in ("clock-first","kernel-first"):
            for arm,(directory,language) in arms.items():
                (out/f"{kind}-{arm}-{layout}").symlink_to(directory/f"{kind}-{language}-{layout}")
    return arms


def observe(args, located, roots, archive, out):
    trial = args.trial
    family, op_name, roles = TRIALS[trial]
    op = located[op_name]
    filename = "lifetime" if family == "word" else "strategies"
    original = json.loads((archive/(filename+"-protocol.json")).read_bytes())
    selected = [tuple(c) for c in original["cases"] if args.full or args.all_cells or tuple(c[:3]) in PICKS[trial]]
    cpu = min(os.sched_getaffinity(0)) if args.cpu is None else args.cpu
    target = 175 if args.full else 30
    if family == "word":
        sampler = module(op/"core/bench/hash-storage/measure.py")
        out.mkdir(parents=True)
        intervals = out/"intervals"
        intervals.mkdir()
        arms = word_programs(trial,roots,out)
        with patch.dict(os.environ,{"VIVE_CLEAR_INTERVALS":str(intervals)}):
            sampler.measure(out,cpu,selected,lambda _,n,m:sampler.model(n,m)[0],target,
                            modes=dict.fromkeys(arms,0),seed=original["seed"],name=filename,per_arm_time=True)
        script_json(HERE/"word_operators"/trial/"review_clock.py",[out])
    else:
        if family == "clear":
            sampler = module(op/"core/bench/sparse-bulk-clear/compare.py")
            sample, parameters = sampler.compare,[roots[roles[0]],roots[roles[1]]]
        elif family == "owner":
            sampler = module(op/SET/"operations.py")
            sample, parameters = sampler.sample,[roots[roles[1]],roots[roles[2]]]
        else:
            sampler = module(op/SET/"word-operations/measure_phases.py")
            paths = {arm:roots[role] for arm,role in zip(("original","bitmap","inverted"),roles,strict=True)}
            sample, parameters = sampler.sample,[paths]
        measure = sampler.measure
        def bounded(directory, core, cases, answer, milliseconds, **options):
            return measure(directory,core,selected,answer,target,**options)
        with patch.object(sampler,"measure",bounded):
            sample(*parameters,out,cpu)
        if args.full:
            replay = replay_tables(family,op,out)
            (out/"replayed.json").write_text(json.dumps(replay,indent=2)+"\n")
    rows = [json.loads(line) for line in (out/(filename+"-samples.jsonl")).read_text().splitlines()]
    groups = [json.loads(line) for line in (out/(filename+"-groups.jsonl")).read_text().splitlines()]
    protocol = json.loads((out/(filename+"-protocol.json")).read_bytes())
    assert protocol["orders"] == original["orders"] and protocol["seed"] == original["seed"]
    assert set(map(tuple,protocol["cases"])) == set(selected)
    by_pid = {r["pid"]:r for r in rows}
    assert len(by_pid) == len(rows)
    admitted = [g for g in groups if g["accepted"]]
    accepted = [by_pid[p] for g in admitted for p in g["pids"]]
    marks = 0
    if family != "owner":
        with (out/"joined.jsonl").open("w") as joined:
            for row in rows:
                count,ns = map(int,(out/"intervals"/f"{row['pid']}.tsv").read_text().split())
                assert count == row["repeats"] and 0 < ns <= row["elapsed_ns"]
                print(json.dumps({"pid":row["pid"],"case":row["case"],"arm":row["arm"],
                                  "repeats":count,"marked_ns":ns,"lifetime_ns":row["elapsed_ns"]}),file=joined)
                marks += count
    mode = "original schedule" if args.full else "all cells at 30 ms" if args.all_cells else "bounded"
    return {"trial":trial,"mode":mode,"cpu":cpu,"sibling":protocol["sibling"],
            "target_ms":target,"seed":original["seed"],"cells":len(selected),"roles":list(protocol["modes"]),
            "joined_region":"phase" if family=="phase" else "clear" if family!="owner" else None,
            "subjects":len(rows),"pilots":sum(r["phase"]=="pilot" for r in rows),"attempts":len(groups),
            "admitted":len(admitted),"marker_intervals":marks,"min_accepted_cpu_wall":min(r["cpu_wall"] for r in accepted),
            "max_accepted_sibling_ticks":max(r["sibling_ticks"] for r in accepted),"raw":str(out)}


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("trial",choices=TRIALS)
    p.add_argument("--repo",type=Path,default=ROOT)
    p.add_argument("--cache",type=Path,default=ROOT/".research-cache/hash-storage-trials")
    p.add_argument("--history",action="store_true")
    p.add_argument("--stage-only",action="store_true")
    p.add_argument("--build-only",action="store_true")
    p.add_argument("--full",action="store_true")
    p.add_argument("--all-cells",action="store_true",help="All original cases with the 30 ms bounded target")
    p.add_argument("--cpu",type=int)
    p.add_argument("--out",type=Path)
    p.add_argument("--output",type=Path)
    p.add_argument("--lake",default=os.environ.get("LAKE","lake"))
    p.add_argument("--rustc",default=os.environ.get("RUSTC"))
    p.add_argument("--cc",default=os.environ.get("CC",shutil.which("clang-18") or "clang"))
    p.add_argument("--cxx",default=os.environ.get("CXX",shutil.which("clang++-18") or "clang++"))
    args = p.parse_args()
    args.repo,args.cache = args.repo.resolve(),args.cache.resolve()
    trial = args.trial
    located = sources(args,trial)
    with cache_lock(args.cache,"history-"+trial):
        archive = history_files(trial,args.cache)
    if args.stage_only:
        result = {"trial":trial,"source_roles":{k:json.loads((v/"source.json").read_bytes()) for k,v in located.items()}}
    elif args.history:
        result = historical(trial,located[TRIALS[trial][1]],archive)
    else:
        with cache_lock(args.cache,"products"):
            products = prepare_products(args,trial,located)
        if args.build_only:
            result = {"trial":trial,"products":{k:str(v) for k,v in products.items()}}
        else:
            out = args.out.resolve() if args.out else Path(tempfile.mkdtemp(prefix="vive-hash-trial-"))/"raw"
            out.parent.mkdir(parents=True,exist_ok=True)
            result = observe(args,located,products,archive,out)
    data = json.dumps(result,indent=2)+"\n"
    if args.output:
        args.output.write_text(data)
    print(data,end="")


if __name__ == "__main__":
    main()

