import collections,itertools,json,os,shutil,subprocess,time
from pathlib import Path
from importlib import import_module
import sys

root=Path("/tmp/xatu-ring-occupancy")
core=Path("/tmp/xatu-rotation-release/core")
sys.path.insert(0,str(core))
digest=import_module("bench.deque-gap.measure").digest
old=Path("/tmp/xatu-shorter-release/timing/wrap_words")
arms=("checked","checked_store","bounds_store","bounds","payload")
def run(argv,**kw):
    argv=list(map(str,argv));now=time.time_ns()
    proc=subprocess.Popen(argv,stdout=subprocess.PIPE,stderr=subprocess.PIPE,text=True,**kw)
    out,err=proc.communicate()
    with (root/"build.jsonl").open("a") as f: print(json.dumps(dict(argv=argv,pid=proc.pid,start_ns=now,end_ns=time.time_ns(),status=proc.returncode,stdout=out,stderr=err)),file=f)
    if proc.returncode: raise RuntimeError((argv,err))
    return out

def header(name):
    s=(core/"runtime/values.h").read_text()
    if name in ("bounds_store","bounds","payload"):
        for cond in ("s->used[i]","!s->used[i]"):
            oldline=f"return i < s->cap && {cond};"
            assert s.count(oldline)==1
            s=s.replace(oldline,"return i < s->cap;")
    for store in ("1","0"):
        line=f"s->used[i] = {store};"
        assert s.count(line)==1
        if name in ("checked_store","bounds_store"):
            s=s.replace(line,f"((volatile unsigned char *)s->used)[i] = {store};")
        if name in ("bounds","payload"):s=s.replace(line,"")
    if name=="payload":
        start=s.index("    size_t n = (size_t)count, old = slots->cap;")
        stop=s.index("    slots->cap = n;",start)
        s=s[:start]+"""    size_t n = (size_t)count;
    unsigned char *data = vv_allocation_result(VV_REALLOC(slots->data, n * elem_size));
    if (!data) return false;
    slots->data = data;
    slots->used = NULL;
"""+s[stop:]
    return s

if __name__=="__main__":
    exe=core/".lake/build/bin/nativeC"
    c=root/"wrap_words.c"
    c.write_text(run([exe,"export",core/"bench/deque-gap/wrap_words.vive","wrap_words_run","vive_wrap_words"]))
    print("generated C equal previously profiled release:",c.read_bytes()==(old/"wrap_words.c").read_bytes(),flush=True)
    for a in arms:
        dest=root/a;dest.mkdir(exist_ok=True)
        (dest/"values.h").write_text(header(a))
        shutil.copy2(core/"runtime/allocation.h",dest/"allocation.h")
        for debug in (False,True):
            obj=dest/("sanitize.o" if debug else "wrap_words.o")
            out=dest/("sanitize" if debug else "run")
            opts=(["-O2","-fsanitize=address,undefined","-fno-omit-frame-pointer"] if debug else ["-O3","-march=x86-64-v3"])
            cc="/usr/bin/gcc" if debug else "/usr/bin/clang"
            run([cc,*opts,"-std=c11","-DVIVE_OBSERVE=0","-I",dest,"-c",c,"-o",obj])
            run([cc,*opts,old/"wrap_words-vive-clock.o",obj,"-pthread","-lm","-ldl","-o",out])
            for n,mode in itertools.product((0,1,2,3,4,7,8,15,16,33,64,4096,65536),range(4)):
                result=run([out,n,mode,1])
                assert int(result.split()[0])==digest("wrap_words",n,mode),(a,n,mode,result)
        (dest/"disasm.txt").write_text(run(["objdump","-d","--no-show-raw-insn","--disassemble=vive_wrap_words",dest/"run"]))
        print(a,"104 checks",flush=True)
