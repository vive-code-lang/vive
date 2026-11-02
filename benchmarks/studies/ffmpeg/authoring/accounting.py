"""Apply the original source-form and Git accounting methods to their frozen inputs."""
import io
import runpy
import shutil
import subprocess
import tarfile
from types import SimpleNamespace

from benchmarks.tokenizer import load_tokenizer


def same(observed, retained, fields):
    for field in fields:
        if observed[field] != retained[field]:
            raise ValueError(f"replayed {field} differs from its retained receipt")


def forms(port, read):
    path = port/"authoring/resource-forms"
    saved = read(path/"results.json")
    study = runpy.run_path(str(path/"replay-tools/study.py"))
    encodings = [load_tokenizer().get_encoding(n) for n in ("o200k_base","cl100k_base")]
    def score(text):
        return {"bytes":len(text.encode()), **{e.name:len(e.encode(text)) for e in encodings}}
    def source(rev, name):
        return subprocess.check_output(["git","-C",port,"show",f"{rev}:ports/ffmpeg/{name}"],text=True)
    variations = {"base":(False,False,False,False), "ordinary":(False,False,False,True),
                  "inline":(False,False,True,True), "bindings":(True,False,False,False),
                  "projection":(False,True,False,False), "both":(True,True,False,False)}
    results = {}
    for name, original in saved["workloads"].items():
        program, boundary = ("transcode","media") if name=="transcode" else ("remux","mux")
        raw = source(original["source"],program+"/"+boundary+".vive")
        driver = score(source(original["source"],program+"/driver.vive"))
        for variant, options in variations.items():
            authored,_ = study["apply_forms"](raw,*options)
            counted = score(authored)
            complete = {k:counted[k]+driver[k] for k in counted}
            same({"boundary":counted,"loop":driver,"complete":complete},
                 original["variants"][variant],("boundary","loop","complete"))
        results[name] = {k:original["variants"][k]["complete"] for k in ("base","bindings")}
    extension = runpy.run_path(str(path/"encode/replay.py"))
    frozen = read(path/"encode/results.json")
    tool = SimpleNamespace(**runpy.run_path(str(path/"forms.py")))
    definitions = source(extension["FORMS"],"authoring/resource-forms/forms.txt")
    engine_source = source(extension["FORMS"],"authoring/resource-forms/forms.py")
    shared = {"forms_one_time":score(definitions),"engine_one_time":score(engine_source)}
    for kind, counts in shared.items():
        if [counts[e.name] for e in encodings] != saved["tokenization"][kind]:
            raise ValueError(f"{kind} token count changed")
    baseline = source(extension["SOURCE"],"encode/codec.vive")
    candidate,_,_ = extension["authored_source"](baseline,tool.contracts(definitions),tool)
    same({"codec_baseline":score(baseline),"codec_authored":score(candidate)},frozen["counts"],("codec_baseline","codec_authored"))
    return {"historical":{"media_and_compiler_evidence":"ports/ffmpeg/authoring/resource-forms/results.json",
                          "encoder_evidence":"ports/ffmpeg/authoring/resource-forms/encode/results.json"},
            "executed":{"shared_definitions_and_expander":shared,"whole_boundary_and_driver_counts":results,"source_variants_recounted":len(variations)*len(results),
                        "encoder_baseline":score(baseline),"encoder_authored":score(candidate),
                        "encoder_expansion_matches_original":tool.expand(candidate,tool.contracts(definitions))==baseline}}


def source_cost(kind,work,root,port,execute,read):
    base = port/"results/recode"
    if kind == "resource-forms":
        return forms(port,read)
    if kind == "hflip-source":
        area = base/"hflip/source-cost"
        original = read(area/"result.json")
        tasks = [("hflip",area/"count.py",[],original,("before_git","after_git","groups","unchanged_row_module"))]
    elif kind == "av-source":
        area = base/"av/authoring"
        original = read(area/"source-cost.json")
        tasks = [("two_stream_av",area/"count.py",[],original,tuple(original))]
    elif kind == "parallel-source":
        area = base/"parallel"
        original = read(area/"source-cost.json")
        tasks = [("parallel",area/"count.py",["--before",original["before_git"],"--after",original["after_git"]],original,
                  ("groups","checked_incremental_authored","complete_checked_application_modules_once"))]
    else:
        area = base/"authoring"
        first = read(area/"gate-review.json")
        gate = work/"gate";gate.mkdir()
        paths = ["ports/ffmpeg/transcode/media.vive","ports/ffmpeg/encode/codec.vive"]
        tree = subprocess.check_output(["git","-C",root,"archive",first["base_revision"],"--",*paths])
        with tarfile.open(fileobj=io.BytesIO(tree)) as t: t.extractall(gate,filter="data")
        with tarfile.open(area/"first-gate-source.tar.gz") as t: t.extractall(gate,filter="data")
        subprocess.run(["patch","-s","-d",gate,"-p1","-i",gate/"bridge-modules.patch"],check=True)
        dest = gate/"ports/ffmpeg/recode";dest.mkdir()
        for name in ("driver.vive","stages.vive"): shutil.copyfile(gate/name,dest/name)
        scratch = read(area/"scratch.json")
        production = read(area/"production.json")
        application = ["--app",production["application_revision"],"--base",production["base_revision"],
                       "--host-base",production["native_base_revision"],"--compiler",production["compiler_revision"],
                       "--resolver-change","fd81f5b02fef3a5db15748f1612365a416aa9b8a",
                       "--resolver-change",production["compiler_revision"]]
        # The current compiler renamed Values to Core. The original counter
        # reads the historical resolver paths, including both published fixes.
        counter = work/"ports/ffmpeg/results/recode/authoring/count.py"
        for rel in ("ports/ffmpeg/results/recode/authoring/count.py", "ports/ffmpeg/source_cost.py", "ports/ffmpeg/reference.py"):
            target = work/rel
            target.parent.mkdir(parents=True,exist_ok=True)
            target.write_bytes(subprocess.check_output(["git","-C",root,"show","8bae6552e:"+rel]))
        tasks = [("scratch",counter,["--scratch",area/"scratch-source.tar.gz"],scratch,
                  tuple(k for k in scratch if k not in ("tiktoken","input_archive"))),
                 ("first-gate",counter,["--gate",gate],first,
                  tuple(k for k in first if k not in ("tiktoken","source_tree"))),
                 ("production",counter,application,production,
                  tuple(k for k in production if k!="tiktoken"))]
    output = {}
    for label, script, cli, original, fields in tasks:
        out = work/(label+".json")
        execute(script,[*cli,"--out",out],work,label)
        fresh = read(out); same(fresh,original,fields)
        output[label] = {"matched_fields":list(fields),"totals":{k:fresh[k] for k in fields if k in
            ("whole_trio","new_bridge_driver_stages","prior_bindings_once","incremental_checked","full_checked_sources_once","checked_incremental_authored","complete_checked_application_modules_once","complete_checked_modules_once","native_including_command_net","new_trace_source_included_in_native")}}
        if "groups" in fresh: output[label]["groups"] = {k:v.get("totals",v.get("net")) for k,v in fresh["groups"].items()}
    return {"historical":{"source":str(area.relative_to(root))},"executed":output}
