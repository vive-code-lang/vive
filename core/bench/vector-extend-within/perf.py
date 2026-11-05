"""Measure one Vec self-extension separately from filling and draining the original vector."""
import csv
import json
import os
from pathlib import Path
import subprocess
import sys

from client import fixture

here = Path(__file__).resolve().parent
core = here.parents[1]
sys.path.insert(0, str(core/"bench/owned-vector"))
from scoped_ir import read

cc, cxx = "/usr/bin/clang-18", "/usr/bin/clang++-18"
flags = ["-O3", "-march=x86-64-v3"]
labels = ["empty", "one-spare", "middle-spare", "middle-relocate", "whole-relocate"]
roles = {"word": ("checked", "alternate", "rust", "cpp"), "owner": ("checked", "rust", "cpp")}

def run(argv):
    p = subprocess.run(argv, text=True, capture_output=True, env=os.environ | {"LD_BIND_NOW":"1"})
    if p.returncode:
        raise RuntimeError((list(map(str, argv)), p.returncode, p.stdout[-350:], p.stderr[-1500:]))
    return p.stdout

def native(issuer, directory, payload, role, source=None):
    src = fixture(directory, payload, direct_words=payload == "word" and role == "checked")
    if source is not None:
        _, _, body = src.read_text().partition("\n")
        if "proc vector_extend_words_within " in source.read_text():
            body = body.replace("call vector_extend_copy_within ", "call vector_extend_words_within ")
        src.write_text("import " + os.path.relpath(source, directory) + "\n" + body)
    bins = issuer/".lake/build/bin"
    checked = run([bins/"vive", "check", src]).strip()
    unit = run([bins/"nativeC", "export", src, "within_trace", "vive_within"])
    sym = run(["lean", "--run", core/"bench/slice-match/query-only/Worker.lean",
               src, "within_trace", "extend_work"]).strip()
    signature = "static inline bool " + sym + "("
    assert unit.count(signature) == 2
    unit = unit.replace(signature, "__attribute__((noinline)) bool within_work(")
    (directory/"unit.c").write_text(unit.replace(sym+"(", "within_work("))
    return checked, sym

def rust_library(output, payload, *, clock=False):
    cfg = (["--cfg", "owned"] if payload == "owner" else []) + (["--cfg","clock"] if clock else [])
    run([os.environ["RUSTC"], "--edition=2021", "--crate-name", "within", "--crate-type=staticlib",
         "-C","opt-level=3", "-C","target-cpu=x86-64-v3", "-C","panic=abort", *cfg, here/"cost.rs", "-o",output])

def build(issuer, out):
    out.mkdir()
    rust = run([os.environ["RUSTC"], "--version"]).strip()
    assert rust.startswith("rustc 1.88.0 ")
    driver = out/"main.o"
    run([cc,*flags,"-std=c11","-c",here/"cost.c","-o",driver])
    cases = [(n, op) for n in (0,7,4096,65536) for op in range(len(labels))]
    controls, workers = {}, {}
    for payload, contenders in roles.items():
        (out/payload).mkdir()
        gold = {}
        for role in contenders:
            directory = out/payload/role
            directory.mkdir()
            exe = directory/"ordinary"
            if role in ("checked","alternate"):
                workers[f"{payload}/{role}"] = native(issuer, directory, payload, role)
                run([cc,*flags,"-std=c11","-I",issuer/"runtime",directory/"unit.c",driver,"-o",exe])
            elif role == "rust":
                rust_library(directory/"stock.a",payload)
                run([cc,driver,directory/"stock.a","-ldl","-lm","-lpthread","-o",exe])
            else:
                opts = ["-DOWNED"] if payload == "owner" else []
                run([cxx,*flags,"-std=c++20",*opts,here/"cost.cpp",driver,"-o",exe])
            for n,op in cases:
                digest = int(run([exe,str(n),str(op)]))
                assert gold.setdefault(f"{n}/{op}",digest) == digest, (payload,role,n,op)
        controls[payload] = gold
        print(payload,len(cases)*len(contenders),"complete controls",flush=True)
    (out/"controls.json").write_text(json.dumps(controls,indent=2)+"\n")
    binding = dict(source=run(["git","-C",core,"rev-parse","HEAD"]).strip(),
                   issuer=run(["git","-C",issuer,"rev-parse","HEAD"]).strip(), workers=workers, rust=rust,
                   cpp=run([cxx,"--version"]).splitlines()[0], cases=len(cases), executions=len(cases)*sum(map(len,roles.values())))
    (out/"sources.json").write_text(json.dumps(binding,indent=2)+"\n")

def count(products, out):
    out.mkdir()
    controls = json.loads((products/"controls.json").read_text())
    rows, profiles = [], []
    for payload, contenders in roles.items():
        for n in (4096,65536):
            for op, label in enumerate(labels):
                for role in contenders:
                    exe = products/payload/role/"ordinary"
                    row = dict(payload=payload,n=n,operation=label,role=role)
                    for scope,symbol in (("whole","vive_within"),("extend","within_work")):
                        output = out/f"{payload}-{n}-{label}-{role}-{scope}.callgrind"
                        val = run(["valgrind","--tool=callgrind","--quiet","--collect-atstart=no",
                                   "--toggle-collect="+symbol,"--callgrind-out-file="+str(output),exe,str(n),str(op)])
                        assert int(val) == controls[payload][f"{n}/{op}"]
                        pid,total,edges = read(output,["within_work"] if scope=="whole" else [])
                        if scope == "whole":
                            edge = edges["within_work"]
                        else:
                            assert total == edge,(output,total,edge)
                        profiles.append([pid,payload,n,label,role,scope,total])
                        row[scope] = total
                    rows.append(row)
        with (out/"paired.tsv").open("w") as stream:
            writer = csv.DictWriter(stream,rows[0],delimiter="\t",lineterminator="\n")
            writer.writeheader()
            writer.writerows(rows)
    (out/"profiles.json").write_text(json.dumps(profiles)+"\n")

if __name__ == "__main__":
    mode,source,out = sys.argv[1:]
    {"build":build,"count":count}[mode](Path(source),Path(out))
