"""Exercise the ordinary Core checker, reference machine, and exported C."""
import argparse
import ctypes as C
import json
import os
from pathlib import Path
import platform
import shutil
import subprocess

from check import equivalent
from check_regions import prepare, SIGNAL, WORD

HERE = Path(__file__).resolve().parent


def host_wrapper(name, types, ret):
    args = list("abc")[:len(types)]
    src = [f"proc raw_{name} in " + " ".join(a+":word" for a in args) + " out?:word ok = out err ="]
    params = []
    locals_ = []
    imports = []
    for a,t in zip(args,types):
        if t == "word":
            params.append(a)
        else:
            local = a+"_fp"
            locals_.append(local+":"+t)
            params.append(local)
            imports.append(f"  fp.from_bits {local} {a}" + (" ?" if t=="f32" else ""))
    if ret != "word":
        locals_.append("result_fp:"+ret)
    if locals_:
        src.append("  locals "+" ".join(locals_))
    src.extend(imports)
    src.append("  call "+name+" "+" ".join(params)+(" out ?" if ret=="word" else " result_fp ?"))
    if ret != "word":
        src.append("  fp.bits out result_fp")
    return "\n".join(src+["  return ok","end",""])


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    for name in ("lean","core","corpus","work"):
        cli.add_argument("--"+name,type=Path,required=True)
    ns = cli.parse_args()
    lean,core,corpus,work = (p.resolve() for p in (ns.lean,ns.core,ns.corpus,ns.work))
    work.mkdir(parents=True,exist_ok=True)
    native = core/".lake/build/bin/nativeC"
    env = dict(os.environ, LEAN_SYSROOT=str(lean.parents[1]))
    env["LEAN_PATH"] = subprocess.check_output(
        [lean.with_name("lake"), "-d", core, "env", "printenv", "LEAN_PATH"], env=env, text=True
    ).strip()
    receipts = []
    def run(label, argv, data=None, status=0):
        argv = list(map(str,argv))
        p = subprocess.run(argv,cwd=HERE,env=env,input=data,capture_output=True)
        receipts.append({"label":label,"argv":argv,"cwd":str(HERE),"exit":p.returncode})
        for stream in ("stdout","stderr"):
            (work/(label+"."+stream)).write_bytes(getattr(p,stream))
        if p.returncode != status:
            raise RuntimeError((label,p.returncode,p.stdout[-1200:],p.stderr[-1200:]))
        return p.stdout
    sources,calls,atomic_count,media_count = prepare(corpus,work,run)
    atom=sources[0].read_text()
    wrappers=[]; exports={}
    for line in atom.splitlines():
        if not line.startswith("proc "):
            continue
        _,name,_,*slots = line.split()
        slots=slots[:slots.index("ok")]
        types=[s.split(":")[1] for s in slots]
        ret=types.pop()
        if ret=="word" and all(t=="word" for t in types):
            exports[name]=name
        else:
            wrappers.append(host_wrapper(name,types,ret))
            exports[name]="raw_"+name
    for source in sources[1:]:
        shutil.copyfile(source,work/source.name)
        for l in source.read_text().splitlines():
            if l.startswith("proc "):
                n=l.split()[1];exports[n]=n
    linked=work/"all.vive"
    linked.write_text("import resample.vive\nimport number.vive\n"+atom+"\n"+"\n".join(wrappers))
    params=[v for name in exports.values() for v in (name,"vive_"+name)]
    run("emit",[native,"export-many",linked,work/"generated",*params])
    requests="".join(exports[name]+" "+" ".join(map(str,a))+"\n" for name,a,*_ in calls).encode()
    (work/"inputs.txt").write_bytes(requests)
    def compare(label, rows):
        diffs = 0
        for case,x in zip(calls,rows,strict=True):
            name,args,expected,w,op = case
            if expected is None:
                assert x=="refused",(label,case,x)
            else:
                assert x!="refused" and equivalent((w,op),expected,int(x)),(label,case,x)
                diffs+=expected!=int(x)
        return diffs
    ref=run("reference",[lean,"--run",HERE/"MachineProbe.lean",linked],requests)
    differences={"reference":compare("reference",ref.decode().splitlines())}
    compiler_ids={}
    for cc in ("clang","gcc"):
        compiler_ids[cc]=run(cc+"-version",[cc,"--version"]).decode().splitlines()[0]
        so=work/(cc+".so")
        run(cc+"-build",[cc,"-std=c11","-O3","-march=native","-frounding-math","-ffp-contract=off","-fno-fast-math",
                         "-shared","-fPIC","-I",core/"runtime",*sorted((work/"generated").glob("*.c")),"-lm","-o",so])
        dll=C.CDLL(str(so));entries={};rows=[]
        for name,args,*_ in calls:
            if name not in entries:
                f=getattr(dll,"vive_"+exports[name]);f.argtypes=[WORD]*len(args)+[C.POINTER(WORD)]
                f.restype=C.c_bool;entries[name]=f
            out=WORD(SIGNAL)
            ok=entries[name](*args,C.byref(out))
            assert ok or out.value==SIGNAL,(cc,name,args,out.value)
            rows.append(str(out.value) if ok else "refused")
        (work/(cc+"-native.stdout")).write_text("\n".join(rows)+"\n")
        differences[cc]=compare(cc,rows)
    result={"host":platform.platform(),"lean":run("lean-version",[lean,"--version"]).decode().strip(),
            "compiler":compiler_ids,"atomic":atomic_count,"media_compositions":media_count,"per_backend":len(calls),
            "checked_refusals":sum(c[2] is None for c in calls),"quiet_nan_differences":differences}
    (work/"commands.json").write_text(json.dumps({"lean_path":env["LEAN_PATH"],"lean_sysroot":env["LEAN_SYSROOT"],
                "commands":receipts},indent=2)+"\n")
    (work/"results.json").write_text(json.dumps(result,indent=2)+"\n");print(json.dumps(result))


if __name__=="__main__":
    main()
