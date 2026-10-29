"""Run the generated in-place sorter on the exact FFmpeg RSTM qsort registration."""
import json
import os
from pathlib import Path
import subprocess
import sys

here=Path(__file__).resolve().parent
issuer,evidence,out=map(Path,sys.argv[1:])
src=here/"borrowed.vive"
out.mkdir()

def run(argv,cwd=None):
    p=subprocess.run(argv,cwd=cwd,text=True,capture_output=True)
    if p.returncode: raise RuntimeError((list(map(str,argv)),p.returncode,p.stdout[-500:],p.stderr[-1800:]))
    return p.stdout

checked=run([issuer/".lake/build/bin/vive","check",src]).strip()
unit=run([issuer/".lake/build/bin/nativeC","export",src,"borrowed_sort","vive_borrowed_record_sort","--trust-foreign-module",src])
(out/"unit.c").write_text(unit)
(out/"alloc.h").write_text("""#include <stdio.h>
#include <stdlib.h>
static void *unexpected_record_allocation(size_t bytes) { fprintf(stderr,"record sort allocated %zu bytes\\n",bytes); abort(); }
#define VV_MALLOC(n) unexpected_record_allocation(n)
#define VV_CALLOC(n,s) unexpected_record_allocation((n)*(s))
#define VV_REALLOC(p,n) unexpected_record_allocation(n)
""")
run([os.environ["CC"],"-std=c11","-O3","-include",out/"alloc.h","-I",issuer/"runtime","-c",out/"unit.c","-o",out/"unit.o"])
source=(evidence/"methods/order_actor.c").read_text()
place="void __wrap_qsort("
assert source.count(place)==1
provider="""
#include <assert.h>
#include <stdbool.h>
extern bool vive_borrowed_record_sort(uint8_t *,size_t,uint64_t,uint64_t,uint64_t,uint64_t *);
static uintptr_t active_low;
static size_t active_bytes, active_stride;
static unsigned exchanged;
bool vive_record_compare(const uint8_t *a,size_t an,const uint8_t *b,size_t bn,uint64_t *relation) {
    uintptr_t x=(uintptr_t)a,y=(uintptr_t)b;
    assert(an==active_stride && bn==active_stride && x>=active_low && y>=active_low);
    assert(x-active_low<=active_bytes-an && y-active_low<=active_bytes-bn);
    assert((x-active_low)%an==0 && (y-active_low)%bn==0 && x!=y);
    int result=observed_order(a,b);
    *relation=result<0 ? 0 : (result>0 ? 2 : 1);
    return true;
}
static void borrowed_qsort(void *base,size_t n,size_t stride) {
    assert(n==6 && stride==8);
    const uint8_t *records=base;
    uint8_t before[6][8];
    for (size_t i=0;i<n;++i) memcpy(before[i],records+i*stride,8);
    active_low=(uintptr_t)base;active_bytes=n*stride;active_stride=stride;
    uint64_t calls=UINT64_MAX;
    assert(vive_borrowed_record_sort(base,n*stride,0,n,stride,&calls));
    assert(calls==(uint64_t)comparisons);
    for (size_t i=0;i<n;++i) {
        size_t j=0; while (j<n && memcmp(before[j],records+i*stride,8)) ++j;
        assert(j<n);
    }
    ++exchanged;
    printf("xatu-borrowed calls=%"PRIu64" before=",calls);
    for (size_t i=0;i<48;++i) printf("%02x",((uint8_t *)before)[i]);
    printf(" after=");for (size_t i=0;i<48;++i) printf("%02x",records[i]);
    putchar('\\n');
}
"""
source=source.replace(place,provider+"\n"+place,1)
old="__real_qsort(base,n,stride,observed_order);"
assert source.count(old)==1
source=source.replace(old,"borrowed_qsort(base,n,stride);")
(out/"actor.c").write_text(source)
controls=json.loads((evidence/"live-records/results.json").read_text())
cases={}
for origin in ("official","git"):
    link=json.loads((evidence/"native"/origin/"stock/link.json").read_text())
    argv=link["argv"][:]
    argv[argv.index("-o")+1]=str(out/(origin+"-actor"))
    index=next(i for i,s in enumerate(argv) if s.endswith("/order_actor.c"))
    argv[index:index+1]=[str(out/"actor.c"),str(out/"unit.o")]
    run(argv,link["cwd"])
    (out/(origin+"-link.json")).write_text(json.dumps(dict(argv=argv,cwd=link["cwd"],original_actor=link["actor"]),indent=2)+"\n")
    for key,case in controls.items():
        origin_key,role,_,route=key.split("/")
        if origin_key!=origin or role!="stock":continue
        folder=out/key.replace("/","-");folder.mkdir()
        film=Path(case["source"])
        args=[out/(origin+"-actor"),"pipe:0" if route=="pipe" else film,case["policy"],folder/"actual.pkt",folder/"actual.pcm"]
        with film.open("rb") as inp,(folder/"actual.out").open("wb") as so,(folder/"actual.err").open("wb") as se:
            st=subprocess.run(args,stdin=inp if route=="pipe" else None,stdout=so,stderr=se).returncode
        raw_name=case["raw_input"]
        raw_root=next(root for root in [evidence/"native",evidence/"layouts"] if (root/origin/"stock/raw"/(raw_name+".pkt")).exists())
        base=raw_root/origin/"stock/raw"/raw_name
        assert st==case["status"],(key,st,case["status"])
        for suffix in (".pkt",".pcm"):
            assert (folder/("actual"+suffix)).read_bytes()==Path(str(base)+suffix).read_bytes(),(key,suffix)
        output=(folder/"actual.out").read_text().splitlines()
        original=Path(str(base)+".out").read_text().splitlines()
        def observable(lines):
            return [l for l in lines if l.startswith(("before ","after ","open=","format=","decoder-open=","packet="))]
        assert observable(output)==observable(original),(key,observable(output),observable(original))
        wire=[l for l in output if l.startswith("xatu-borrowed")]
        assert len(wire)==len(case["physical"]),(key,output,case["physical"])
        cases[key]=dict(argc=list(map(str,args)),status=st,original=str(base),packet=(folder/"actual.pkt").stat().st_size,
                        pcm=(folder/"actual.pcm").stat().st_size,wire=wire)
report=dict(source=run(["git","-C",here,"rev-parse","HEAD"]).strip(),issuer=run(["git","-C",issuer,"rev-parse","HEAD"]).strip(),
            checked=checked,frontend="noescape foreign leaf with module-scoped grant",cases=cases)
(out/"qualification.json").write_text(json.dumps(report,indent=2)+"\n")
print("Actual Nintendo registrations:",len(cases),"complete packet and PCM byte comparisons")
