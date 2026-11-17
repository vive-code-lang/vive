/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
/* Additive copy: surface/tests/resources/iteration-local-owners/actor.c,
 * commit 112518708ac64f2e81d1721285791b66cdfad5ce, blob 3e0a2319d915248815e0a075c424f378e6df2329,
 * SHA256 8998222dcf4db4823555475a25ac24eb6944b09c91216c2b2cab781c1f3cff97.
 * Changes: reset/select one fault profile; il_read at index1 actually returns AND
 * logs success256 or refusal64. Open,close,identity,events/counts remain unchanged.
 * Original actor is retained byte-identically. No host-returned-word overwrite.
 */
#include "actor-fault.h"
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
struct event { const char *op; uint64_t handle; bool ok; uint64_t value; };
static struct event events[24];
static uint64_t event_count, open_calls, acquisitions, read_calls, close_calls;
static uint64_t live_handle, open_error, read_error, close_error, fault_kind;
static void require(bool condition) { if (!condition) abort(); }
static void event(const char *op, uint64_t handle, bool ok, uint64_t value) {
    require(event_count<24);
    events[event_count++]=(struct event){op,handle,ok,value};
}
void il_begin(uint64_t o, uint64_t r, uint64_t c) {
    require(!live_handle && o<=4 && r<=4 && c<=4);
    event_count=open_calls=acquisitions=read_calls=close_calls=live_handle=0;
    open_error=o; read_error=r; close_error=c; fault_kind=0;
}
void il_fault(uint64_t kind) {
    require(!open_calls && !live_handle && kind<=2);
    require(kind!=1 || read_error!=1);
    require(kind!=2 || read_error==1);
    fault_kind=kind;
}
bool il_open(uint64_t index, uint64_t *handle, uint64_t *data) {
    require(handle && data && handle!=data && index<4 && index==open_calls && !live_handle);
    ++open_calls;
    if (index==open_error) { *data=5; event("open",0,false,5); return false; }
    live_handle=101+index; *handle=live_handle; *data=0; ++acquisitions;
    event("open",live_handle,true,0); return true;
}
bool il_read(uint64_t handle, uint64_t *data) {
    require(data && live_handle && handle==live_handle); ++read_calls;
    bool ok=handle-101!=read_error; *data=ok ? handle-100 : 6;
    if (handle==102 && fault_kind==1) { require(ok); *data=256; }
    if (handle==102 && fault_kind==2) { require(!ok); *data=64; }
    event("read",handle,ok,*data); return ok;
}
bool il_close(uint64_t handle, uint64_t *data) {
    require(data && live_handle && handle==live_handle); ++close_calls;
    bool ok=handle-101!=close_error; live_handle=0; *data=ok ? 0 : 7;
    event("close",handle,ok,*data); return ok;
}
void il_report(void) {
    printf("{\"events\":[");
    for (uint64_t i=0;i<event_count;++i) {
        struct event e=events[i];
        printf("%s[\"%s\",%" PRIu64 ",%s,%" PRIu64 "]",i ? "," : "",e.op,e.handle,e.ok ? "true":"false",e.value);
    }
    printf("],\"open_calls\":%" PRIu64 ",\"acquisitions\":%" PRIu64 ",\"read_calls\":%" PRIu64 ",\"close_calls\":%" PRIu64 ",\"live_handles\":[",open_calls,acquisitions,read_calls,close_calls);
    if (live_handle) printf("%" PRIu64,live_handle);
    printf("]}");
}
bool il_end(void) { return live_handle==0 && acquisitions==close_calls; }
