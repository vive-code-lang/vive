"""Emit the original marked C client from its 48 captured wire records."""
import json


def blob(data):
    return "{"+",".join(str(x) for x in data)+"}"


def write_client(capture, products):
    records=json.loads((capture/"capture.json").read_text())["records"]
    header=['#include <stdbool.h>','#include <stdint.h>','#include <stddef.h>','#include <stdlib.h>','#include <stdio.h>','#include <string.h>','#include <valgrind/callgrind.h>']
    funcs=[("natural_http_request",5),("natural_http_stock_request",8),("natural_http_dynamic_request",10)]
    groups=[name for name,_ in funcs]
    for f,k in funcs:
        header.append("extern bool vive_"+f+"(const uint8_t*,size_t,"+("const uint8_t*,size_t," if k!=10 else "")+",".join(["uint64_t*"]*k)+");")
    header.append("struct req { const uint8_t *wire,*collection; size_t len,name_len; uint64_t expected[10]; };")
    rows=[]
    for r in records:
        idx=r["index"]; data=(capture/f"wire-{idx:02d}.bin").read_bytes(); c=r["collection"].encode()
        header.append(f"static const uint8_t wire{idx}[]="+blob(data)+";")
        ex=[3 if r["method"]=="PATCH" else 4,r["id_at"],len(r["id"]),r["body_at"],r["body_len"],0,0,0,data.index(c),len(c)]
        assert data[ex[1]:ex[1]+ex[2]].decode()==r["id"]
        rows.append('{wire%d,(const uint8_t*)"%s",%d,%d,%s}'%(idx,r["collection"],len(data),len(c),blob(ex)))
    header.append("static const struct req rows[]={"+",\n".join(rows)+"};")
    header.append("static uint64_t outputs[48][10]; static bool status[48];")
    header.append("int main(void){bool rev=getenv(\"ORDER\")[0]=='1';")
    for f,k in funcs:
        call="vive_"+f+"(r->wire,r->len,"+("r->collection,r->name_len," if k!=10 else "")+",".join(f"&outputs[j][{i}]" for i in range(k))+")"
        header.append("for(int phase=0;phase<2;++phase){ if(phase){CALLGRIND_ZERO_STATS;CALLGRIND_START_INSTRUMENTATION;}"
              "for(size_t i=0;i<48;++i){size_t j=rev?47-i:i;const struct req *r=&rows[j];status[j]="+call+";}"
              'if(phase){CALLGRIND_DUMP_STATS_AT("'+f+'");CALLGRIND_STOP_INSTRUMENTATION;}'
              'for(size_t j=0;j<48;++j)if(!status[j]||memcmp(outputs[j],rows[j].expected,'+str(k)+'*sizeof(uint64_t)))return 1;}')
    header.append('puts("48 actual requests x 3 complete parsers");}')
    (products/"replay.c").write_text("\n".join(header)+"\n")
