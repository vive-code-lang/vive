"""Physical nullary guard holdouts, adapted from Jeff/Mogball review packet."""
from pathlib import Path
import copy,importlib.util,json,os,re,shutil,subprocess,time
e=Path(__file__).resolve().parent
repo=Path(os.environ.get("VIVE_REPO", e.parents[3])).resolve()
work=Path(os.environ["ARTIFACTS"]).resolve();work.mkdir(parents=True,exist_ok=False)
original=repo/"surface/tests/public-outcomes/effects";nested=repo/"surface/tests/resources/nested";core=repo/"core"
spec=importlib.util.spec_from_file_location("maintained_effects",original/"replay.py");o=importlib.util.module_from_spec(spec);spec.loader.exec_module(o)
lake=Path(os.environ["LAKE"]).absolute();ct=o.CONTRACT
env={**os.environ,"PATH":str(lake.parent)+":"+os.environ["PATH"],"PYTHONDONTWRITEBYTECODE":"1","GIT_CONFIG_COUNT":"1","GIT_CONFIG_KEY_0":"core.fsmonitor","GIT_CONFIG_VALUE_0":"false","LEAN_NUM_THREADS":"1"}
source=work/"source";source.mkdir(exist_ok=True)
for n in ["entry","bridge"]:
    text=(original/(n+".vive")).read_text().replace("import worker as w;","import worker as w;\nimport contracts as c;").replace("run(probe:","run(first:c.Signal, probe:").replace("report:w.Report)","report:w.Report, last:c.Signal)")
    (source/(n+".vive")).write_text(text)
for src in [repo/"surface/tests/modules/resources/worker.vive",repo/"surface/tests/public-outcomes/contracts.vive"]:shutil.copyfile(src,source/src.name)
model=work/"model.vive";model.write_text(o.model.source(ct["provider"]))
corpus=json.loads((e/"cases.json").read_text());rows=corpus["cases"]
assert len(rows)==34 and corpus["provider"]==ct["provider"]
assert [row["case"] for row in rows[:20]]==ct["cases"]
valid=next(c for c in ct["cases"] if c["id"]=="valid-zero")
commands=[];result={}
revision=subprocess.check_output(["git","rev-parse","HEAD"],cwd=repo,text=True).strip()
tools=os.environ["CORE_TOOLS_BUILT_FROM"]
subprocess.run(["git","diff","--exit-code",tools,"--","core"],cwd=repo,check=True)
assert not subprocess.check_output(["git","status","--porcelain"],cwd=repo).strip()
metadata=dict(status="running",source=revision,core_tools=tools,freeze="8ab8d6d9")
def run(label,argv,cwd=core,stdout=None,code=0):
    argv=list(map(str,argv));t=time.time_ns()
    with (stdout or work/(label+".stdout")).open("wb") as so,(work/(label+".stderr")).open("wb") as se:
        p=subprocess.Popen(argv,stdout=so,stderr=se,cwd=cwd,env=env)
        try:p.wait(timeout=180)
        except subprocess.TimeoutExpired:
            p.kill();p.wait();raise
    commands.append(dict(label=label,argv=argv,pid=p.pid,exit=p.returncode,start=t,end=time.time_ns(),affinity=sorted(os.sched_getaffinity(0))))
    if p.returncode!=code:raise RuntimeError((label,p.returncode,(work/(label+".stderr")).read_text()[-1750:]))
    return (stdout or work/(label+".stdout")).read_text()
def save():
    (work/"result.json").write_text(json.dumps(dict(metadata,groups=result,commands=commands),indent=2)+"\n")
def emit(key,entry,mode,provider):
    ir=work/(key+".vive")
    run(key+"-surface",[repo/"surface/vive","emit-core-export",source/"entry.vive","--entry",entry,"--calls",mode,"--core-library",provider,"--lake",lake,"--core-query","compiled","--output",ir])
    run(key+"-admit",[core/".lake/build/bin/vive","check",ir])
    return ir
def modeled(key,ir,cases):
    output=run(key+"-reference",[lake,"env","lean","--run",repo/"surface/tests/results/Reference.lean",ir,"surface_export",*[",".join(map(str,row["words"])) for row in cases]])
    observed=[json.loads(s) for s in output.splitlines()]
    expected=[dict(inputs=row["words"],ok=row["expected"]["status"]=="returned",words=row["expected"]["words"],fault=None) for row in cases]
    assert observed==expected,(key,observed,expected)
    return dict(count=len(cases),observations=observed)
def export(key,ir):
    c=work/(key+".c");run(key+"-export",[core/".lake/build/bin/nativeC","export",ir,"surface_export","vive_public","--trust-foreign-module",o.LIBRARY],stdout=c)
    return c
def native(key,c,cc,mode,cases,mutated=False):
    label=key+"-"+Path(cc).name+"-"+mode;exe=work/(label+".bin")
    flags={"normal":["-O2"],"san":["-O1","-g","-fno-pie","-no-pie","-fsanitize=address,undefined","-fno-sanitize-recover=all","-fno-omit-frame-pointer"]}[mode]
    run(label+"-cc",[cc,"-std=c11",*flags,"-I",core/"runtime","-I",nested,c,e/"physical.c","-o",exe])
    captures=[]
    for row in cases:
        record=json.loads(run(label+"-"+row["id"],[exe,*row["argv"]]))
        want=copy.deepcopy(row["expected"])
        if mutated:
            want["events"]=valid["expected"]["events"];want["finalizations"]=valid["expected"]["finalizations"]
        assert record==want,(label,row["id"],record,want)
        assert not (work/(label+"-"+row["id"]+".stderr")).stat().st_size
        captures.append(record)
    return dict(count=len(captures),observations=captures)
def delay(ir,pos):
    text=ir.read_text();match=re.search(r"(?ms)^proc surface_export .*?^end$",text);assert match
    body=match[0];formal=re.match(r"proc surface_export in (.*?) ok ",body).group(1).split()[pos].split(":")[0]
    guard=re.search(rf"(?m)^  le {formal} 1 else (\w+)\n",body);assert guard,(formal,body[:800])
    instr=guard[0];body=body[:guard.start()]+body[guard.end():]
    body,n=re.subn(r"(?m)^(\w+:\n)((?:  drop \w+\n)+  return ok)$",lambda m:m[1]+instr+m[2],body);assert n==1
    return text[:match.start()]+body+text[match.end():]
save()
try:
    for entry in ["run","forwarded"]:
        for mode in ["inline","shared"]:
            key=entry+"-"+mode
            physical=emit(key+"-physical",entry,mode,o.LIBRARY)
            modeled_ir=emit(key+"-model",entry,mode,model)
            rec=result[key]=dict(reference=modeled(key,modeled_ir,rows),native={},delayed={});c=export(key,physical)
            for cc in [os.environ.get("GCC",shutil.which("gcc")),os.environ.get("CLANG_SANITIZER",shutil.which("clang"))]:
                rec["native"][cc]={fg:native(key,c,cc,fg,rows) for fg in ["normal","san"]}
            for pos,k in [(0,"first"),(9,"last")]:
                label=key+"-delayed-"+k;case=[r for r in rows if r["id"]==k+"-invalid-2"]
                p=work/(label+".vive");p.write_text(delay(physical,pos))
                ref=work/(label+"-model.vive");ref.write_text(delay(modeled_ir,pos))
                run(label+"-admit",[core/".lake/build/bin/vive","check",p])
                run(label+"-model-admit",[core/".lake/build/bin/vive","check",ref])
                num=modeled(label,ref,case);mc=export(label,p)
                rec["delayed"][k]=dict(reference_agrees_with_trap=num,detected_by={cc:native(label,mc,cc,"normal",case,True) for cc in [os.environ.get("GCC",shutil.which("gcc")),os.environ.get("CLANG",shutil.which("clang"))]})
            save();print(key,rec['reference']['count'],'Reference; native profiles passed',flush=True)
    assert subprocess.check_output(["git","rev-parse","HEAD"],cwd=repo,text=True).strip()==revision
    assert not subprocess.check_output(["git","status","--porcelain"],cwd=repo).strip()
    metadata["status"]="passed"
    save();print("command receipts",len(commands))
except BaseException as error:
    metadata.update(status="failed",error=repr(error))
    raise
finally:
    save()
