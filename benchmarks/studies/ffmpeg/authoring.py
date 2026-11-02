"""Replay frozen FFmpeg authoring submissions, their original graders and source counts."""
import argparse
import io
import json
import os
from pathlib import Path
import subprocess
import sys
import tarfile
import tempfile


ROOT = Path(__file__).resolve().parents[3]
PORT = ROOT / "ports/ffmpeg"
AUTH = PORT / "authoring"
sys.path[:0] = [str(Path(__file__).with_name("authoring")), str(ROOT)]
from benchmarks.tokenizer import load_tokenizer, python_command, select_environment
from accounting import source_cost
from source_forms import codecs, containers

PCM = "88f4d5bec7825ea1a3f4f18b4b84d7dade904a54"
PAETH = "787f484a3"
ENCODE = "54d3812b765b03f4f54c2eaa7fcdb63dba4a4adf"
RECODE = "a096baad8cf1b459545ac04a481d6772cadd0fe6"
TRANSCODE = "73f88470bd5d2c50b5ba9bceca22060922732b5d"
ENCODER_ORACLE = "bf2113a06df163da4a2c9dc5204a48cc91888dea"
TOKENIZERS = ("o200k_base", "cl100k_base")


def read(path):
    return json.loads(path.read_text())


def blob(revision, path):
    return subprocess.check_output(["git", "-C", ROOT, "show", f"{revision}:ports/ffmpeg/{path}"])


def size_and_tokens(text):
    tiktoken = load_tokenizer()
    return {"bytes": len(text.encode()), **{name: len(tiktoken.get_encoding(name).encode(
        text, disallowed_special=())) for name in TOKENIZERS}}


def count(revision, path, expected=None):
    row = size_and_tokens(blob(revision, path).decode())
    if expected and any(row[k] != expected[k] for k in row if k in expected):
        raise ValueError(f"{revision}:{path} source counts differ: {row} vs {expected}")
    return {"revision": revision, "path": "ports/ffmpeg/"+path, **row}


def stage(work, revision, extra=()):
    tree = work / revision
    tree.mkdir()
    paths = [":(glob)ports/ffmpeg/**/*.py", *extra]
    data = subprocess.check_output(["git", "-C", ROOT, "archive", revision, "--", *paths])
    with tarfile.open(fileobj=io.BytesIO(data)) as archive:
        archive.extractall(tree, filter="data")
    return tree


def archive_json(path, member):
    with tarfile.open(path) as archive:
        return json.load(archive.extractfile(member))


def execute(script, args, work, label, expected_exit=0, media_pipes=False):
    log = work / (label + ".log")
    with log.open("w") as f:
        runtime = python_command()
        if media_pipes and sys.platform == "darwin":
            runtime.append(Path(__file__).with_name("authoring")/"pipe_grader.py")
        job = subprocess.run([*runtime, script, *map(str, args)], stdout=f, stderr=f, cwd=ROOT)
    if job.returncode != expected_exit:
        raise RuntimeError(f"{label}: exit {job.returncode}; {log.read_text()[-2200:]}")
    return log


def reference(cache, requested, default):
    return requested or cache / default / "stock"


def packets(kind, args, work):
    pcm = kind == "pcm24"
    evidence = AUTH / ("first.json" if pcm else "paeth/first.json")
    record = read(evidence)
    rev, rel = (PCM, "authoring/") if pcm else ("be57056dc222aae15ec3b792d60ec3f31a04b2ca", "authoring/paeth/")
    rows = [count(rev, rel+c["source"], c.get("source_tokens", c)) for c in record["candidates"]]
    result = {"historical": record, "sources": rows, "attempts": "Two independently authored first submissions, zero repairs."}
    if pcm:
        mapped = read(AUTH / "mapped.json")
        result["integrator_after_change"] = {"source": count(PCM, "pcm24.vive", mapped["candidates"][0]),
                                            "historical": mapped, "blind_submission": False}
    if args.recount_only:
        return result
    native = args.native_c or args.cache / "authoring-pilot/toolchain/nativeC"
    if not pcm and not args.native_c:
        native = args.cache.parent / "vive-sync/worktrees/coverage-before/core/.lake/build/bin/nativeC"
    grader = PCM if pcm else PAETH
    tree = stage(work, grader, ["core/runtime", "ports/ffmpeg/authoring/paeth/exhaustive.c"] if not pcm else ["core/runtime"])
    candidates = []
    for row in rows:
        p = work / Path(row["path"]).name
        p.write_bytes(blob(rev, rel+p.name))
        candidates.append(p)
    script = tree / ("ports/ffmpeg/authoring/check.py" if pcm else "ports/ffmpeg/authoring/paeth/grade.py")
    stock = reference(args.cache,args.stock_build,"full-media-builtin-release")
    common = ["--native-c", native, "--reference", stock/"ffmpeg", "--compiler-revision",
              args.compiler_revision or (record["core_revision"] if pcm else "b5df8260c36f9208b1617c1a51c9fc84aace0bed")]
    report = work / "graded.json"
    execute(script,[*common,"--report",report,*candidates],work,"first")
    fresh = read(report)
    for old,new in zip(record["candidates"],fresh["candidates"],strict=True):
        for field in (("build","trials_passed") if pcm else ("build","passed","exhaustive_left_up_corner_triples")):
            if old[field] != new.get(field): raise ValueError(f"{new['source']}: {field}: {new}")
    result["executed"] = fresh
    if pcm:
        followup = work/"pcm24.vive"
        followup.write_bytes(blob(PCM,"pcm24.vive"))
        # This representation was introduced after the two first submissions.
        mapped_compiler = args.mapped_native_c or args.cache.parent/"vive-sync/worktrees/coverage-before/core/.lake/build/bin/nativeC"
        mapped_rev = args.mapped_compiler_revision or "b5df8260c36f9208b1617c1a51c9fc84aace0bed"
        report = work/"mapped-graded.json"
        execute(script,["--native-c",mapped_compiler,"--compiler-revision",mapped_rev,
                        "--reference",stock/"ffmpeg","--report",report,followup],work,"mapped")
        current = read(report)
        if current["candidates"][0].get("trials_passed") != mapped["candidates"][0]["trials_passed"]:
            raise ValueError(f"mapped representation grade changed: {current}")
        result["integrator_after_change"]["executed"] = current
    return result


def hflip_row(args, work):
    evidence = PORT/"results/transcode/hflip"
    record = read(evidence/"bench-first-grade.json")
    expected = read(evidence/"bench.json")["source_comparison"]["full_source_including_comments"]
    rows = [count(v["source_revision"],v["path"].removeprefix("ports/ffmpeg/"),
                  {"bytes":v["bytes"],**v["tokens"]}) for v in expected.values()]
    result = {"historical":record,"sources":rows,"attempts":"The independent C first submission passed without repair. The checked row was an existing release."}
    if args.recount_only: return result
    release = args.release or args.cache/"releases"/record["checked_release"]
    oracle = work/"check.c"
    oracle.write_bytes(blob(record["checked_release"],"hflip/check.c"))
    source = work/"first.c"
    source.write_bytes(blob(record["frozen_c_source"]["revision"],"authoring/hflip/first.c"))
    generated = None
    if args.native_c:
        tree = stage(work,record["checked_release"],["core/runtime","ports/ffmpeg/hflip.vive"])
        generated = work/"hflip_row.c"
        generated.write_bytes(subprocess.check_output([args.native_c,"export",tree/"ports/ffmpeg/hflip.vive",
                                                       "hflip_row","vive_hflip_row"]))
    outcomes = {}
    for profile, folder, flags in (("ordinary","public",[]),("ASan+UBSan","public-sanitized",
            ["-fsanitize=address,undefined","-fno-sanitize-recover=all","-fno-omit-frame-pointer"])):
        subjects = {"first-c":source,"checked":generated or release/folder/"hflip_row.o"}
        outcomes[profile] = {}
        for arm, unit in subjects.items():
            binary = work/(folder+"-"+arm)
            include = ["-I",tree/"core/runtime"] if generated else []
            subprocess.run([os.environ.get("CC","cc"),"-std=c11","-O3",*flags,*include,unit,oracle,"-o",binary],check=True)
            grade = subprocess.run([binary],check=True,capture_output=True,text=True)
            if grade.stdout.strip()!=record["direct"][profile] or grade.stderr:
                raise ValueError(f"{profile} {arm}: {grade.stdout} {grade.stderr}")
            outcomes[profile][arm]=grade.stdout.strip()
    result["executed"] = {"direct_row_grades":outcomes,
        "checked_row": "fresh export at "+args.compiler_revision if generated else "original release objects"}
    return result


def scheduler(kind, args, work):
    if kind == "encode":
        record = read(AUTH/"encode/results.json")
        cases = record["runs"]
        src = record["source_tokens"]["rows"]
        rows = [count(cases[key]["candidate_revision"], "authoring/encode/"+name, src[name])
                for key,name in (("first-baseline","first.c"),("repair-baseline","repaired.c"))]
        rows += [count(ENCODE, path, src[path]) for path in ("encode/driver.vive","encode/codec.vive")]
        c = blob(cases["first-baseline"]["candidate_revision"],"authoring/encode/first.c").decode()
        prototypes = size_and_tokens(c[c.index("bool ve_input_open("):c.index("\n\nstruct Encode")+1])
        if any(prototypes[k] != src["C native prototypes (also in the whole file)"][k] for k in prototypes):
            raise ValueError("encoder prototype token counts differ")
        source_parts = {"c_prototypes_included_in_whole_file":prototypes,
                        "vive_scheduler_plus_bindings":{k:rows[2][k]+rows[3][k] for k in TOKENIZERS}}
        if source_parts["vive_scheduler_plus_bindings"] != record["source_tokens"]["vive_total"]:
            raise ValueError("encoder scheduler and binding token totals differ")
        historical = {"first_failure": record["first_failure"], "runs": {k:v["oracles"] for k,v in cases.items()},
                      "coverage_per_passing_suite": record["coverage_per_passing_suite"],
                      "raw_archive": "ports/ffmpeg/authoring/encode/evidence.tar.gz",
                      "selected": read(AUTH/"encode/selected.json")["encoder"],
                      "acquired": read(AUTH/"encode/acquired/receipt.json")["encoder"]}
        attempts = "One independent C first submission and one grader-authored repair. The Vive scheduler was production code."
    elif kind == "transcode":
        record = read(AUTH/"transcode/results.json")
        rows = [count(record["first_submission"] if path.endswith(".c") else TRANSCODE,path,expected)
                for path,expected in record["source_tokens"].items()]
        historical = {**record, "raw_grade": "ports/ffmpeg/authoring/transcode/first-grade.json"}
        attempts = "One independent C first submission with zero repairs. The Vive implementation had already been tested."
    else:
        record = read(AUTH/"recode/results/qualification.json")
        with tarfile.open(AUTH/"recode/results/evidence.tar.gz") as t:
            if t.extractfile("candidate/serial.c").read() != (AUTH/"recode/serial.c").read_bytes():
                raise ValueError("serial C differs from the compiled archive member")
        rows = [count("aa41065d2","authoring/recode/serial.c"), count(RECODE,"recode/driver.vive")]
        historical = {"qualification": record["scopes"], "process_timing_rows":record["timing_raw_rows"],
                      "raw_archive":"ports/ffmpeg/authoring/recode/results/evidence.tar.gz"}
        attempts = "The serial C scheduler was written with the protocol and oracle available. Its token counts are derived here."
    result = {"historical":historical, "sources":rows, "attempts":attempts}
    if kind == "encode":
        result["source_parts"] = source_parts
    if args.recount_only: return result
    if kind == "encode":
        root = stage(work,ENCODER_ORACLE)
        script = root/"ports/ffmpeg/encode/check.py"
        base = args.release or args.cache/"releases"/ENCODE
        stock = reference(args.cache,args.stock_build,"full-media-builtin-release")
        rows = [("first-c",base/"c-control-first","c",1), ("checked",base/"c-control-first","vive",0),
                ("repaired-c",base/"c-control-repaired","c",0)]
    elif kind == "transcode":
        root = stage(work,record["checker"])
        script = root/"ports/ffmpeg/transcode/check.py"
        stock = reference(args.cache,args.stock_build,"vive-media-twelve-builtin")
        rows = [("first-c",args.c_pair or args.cache/"transcode-authoring/c/grade",None,0),
                ("checked",args.release or args.cache/"releases"/TRANSCODE,None,0)]
    else:
        root = stage(work,RECODE)
        script = root/"ports/ffmpeg/recode/check.py"
        stock = reference(args.cache,args.stock_build,"full-media-builtin-release")
        base = args.release or args.cache/"releases"/RECODE/"serial-c-control"
        rows = [(arm,base,arm,0) for arm in ("c","vive")]
    reports = {}
    for label, pair, arm, exit_code in rows:
        report = work/(label+".json")
        public = pair/"hybrid" if kind == "transcode" else pair/"public"/arm
        diagnostic = pair/"diagnostic" if kind == "transcode" else pair/"diagnostic"/arm
        cli = ["--stock-build",stock,"--public",public/"vive-ffmpeg","--diagnostic",diagnostic/"vive-ffmpeg","--report",report]
        if kind != "encode": cli += ["--source-revision",TRANSCODE if kind=="transcode" else RECODE]
        execute(script,cli,work,label,exit_code,media_pipes=True)
        if exit_code:
            failed = read(report)
            if failed != archive_json(AUTH/"encode/evidence.tar.gz", "reports/failed-2.json"):
                raise ValueError(f"first encoder mismatch changed: {failed}")
            reports[label] = {"exit":exit_code, "first_mismatch":failed["first_failure"]}
        else:
            reports[label] = read(report)
    good = [reports[label] for label,_,_,code in rows if code == 0]
    fields = record["asan_ubsan_sections_equal_on_all_four_arms"] if kind == "transcode" else list(good[0])
    if any(good[0][key] != good[1][key] for key in fields): raise ValueError("paired oracle outputs differ")
    if kind == "encode":
        retained = archive_json(AUTH/"encode/evidence.tar.gz","reports/vive-1.json")
        score_fields = [key for key in retained if key not in ("stock_version","programs")]
    elif kind == "transcode":
        retained = read(AUTH/"transcode/first-grade.json")
        score_fields = fields
    else:
        retained = archive_json(AUTH/"recode/results/evidence.tar.gz","qualify/oracle.json")
        score_fields = ["cases","observations","pictures"]
    if any(good[0][key] != retained[key] for key in score_fields):
        raise ValueError("fresh oracle observations differ from the retained report")
    result["executed"] = {"matched_historical_fields":score_fields,"ordinary_reports": {label:{k:len(v) for k,v in r.items() if isinstance(v,(dict,list))}
        if "first_mismatch" not in r else r for label,r in reports.items()}, "equal_report_fields":fields}
    return result


def retained_evidence(study):
    from benchmarks.coverage import records
    row = next(row for row in records() if row['id'] == 'ffmpeg-authoring-'+study)
    observations = {}
    for reference in row['evidence']:
        if reference.endswith('.json'):
            if ':' in reference:
                data = subprocess.check_output(['git', '-C', ROOT, 'show', reference])
            else:
                data = (ROOT/reference).read_bytes()
            observations[reference] = json.loads(data)
    return {'study': study, 'mode': 'retained evidence', 'model_calls': 0, 'observations': observations}


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("study",choices=("pcm24","paeth","hflip-row","encode","transcode","recode","resource-forms","recode-source","hflip-source","parallel-source","container-source","codec-source","av-source"))
    common_git = Path(subprocess.check_output(["git","-C",ROOT,"rev-parse","--path-format=absolute","--git-common-dir"],text=True).strip())
    p.add_argument("--cache",type=Path,default=common_git.parent/".research-cache/ffmpeg",help="original media build and release cache")
    p.add_argument("--upstream",type=Path,help="pinned FFmpeg 8.1.1 source tree for the codec source counter")
    p.add_argument("--stock-build",type=Path,help="stock FFmpeg 8.1.1 directory")
    p.add_argument("--native-c",type=Path,help="historical storage-aware nativeC for packet studies")
    p.add_argument("--compiler-revision",help="revision of an explicitly selected nativeC")
    p.add_argument("--mapped-native-c",type=Path,help="storage-aware nativeC with packed PCM24 support")
    p.add_argument("--mapped-compiler-revision",help="revision of an explicitly selected packed PCM24 compiler")
    p.add_argument("--release",type=Path,help="selected checked/pair directory for the command study")
    p.add_argument("--c-pair",type=Path,help="transcode first C grade directory")
    modes = p.add_mutually_exclusive_group()
    modes.add_argument("--evidence-only",action="store_true",help="read the published source counts and grader observations")
    modes.add_argument("--recount-only",action="store_true",help="recount retained sources with the selected tokenizer and skip grading")
    p.add_argument("--tokenizer-env",type=Path,default=os.environ.get("VIVE_BENCH_TOKEN_ENV"),
                   help="Python environment containing tiktoken for fresh source counts")
    p.add_argument("--work",type=Path,help="new directory to retain fresh grader reports and logs")
    p.add_argument("--out",type=Path,help="write the compact study report as JSON")
    args = p.parse_args()
    if args.evidence_only:
        text = json.dumps(retained_evidence(args.study), indent=2)+"\n"
        if args.out: args.out.write_text(text)
        else: print(text, end="")
        return
    select_environment(args.tokenizer_env)
    if args.native_c and not args.compiler_revision: p.error("--native-c requires --compiler-revision")
    if args.mapped_native_c and not args.mapped_compiler_revision: p.error("--mapped-native-c requires --mapped-compiler-revision")
    for option in ("cache","stock_build","release","c_pair","native_c","mapped_native_c","work"):
        if value := getattr(args,option):
            setattr(args,option,value.resolve())
    with tempfile.TemporaryDirectory(prefix="vive-ffmpeg-authoring-") as tmp:
        work = args.work or Path(tmp)
        if args.work: work.mkdir(parents=True)
        if args.study in ("pcm24","paeth"): report = packets(args.study,args,work)
        elif args.study == "hflip-row": report = hflip_row(args,work)
        elif args.study in ("encode","transcode","recode"): report = scheduler(args.study,args,work)
        elif args.study == "container-source": report = containers(ROOT,size_and_tokens)
        elif args.study == "codec-source": report = codecs(ROOT,work,args.cache,args.upstream,size_and_tokens)
        else: report = source_cost(args.study,work,ROOT,PORT,execute,read)
        data = {"study":args.study,"tokenizers":list(TOKENIZERS),"tiktoken":load_tokenizer().__version__,
                "model_calls":0,"metric":"Complete authored source tokens including comments. The historical trials did not measure billed model tokens or total agent work.", **report}
        text = json.dumps(data,indent=2)+"\n"
        if args.out: args.out.write_text(text)
        else: print(text,end="")


if __name__ == "__main__":
    main()
