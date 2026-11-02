#include "../owned-vector/owner_trace.h"
#include "vive_core.h"

static const vv_owner *backing;
static unsigned snapshots, probes, kept, survivors[trace_capacity], earlier_drops[trace_capacity];
static uint64_t n;

static bool snapshot(vv_slice *out, const void *data, size_t len, uint64_t start, uint64_t amount, size_t stride) {
    assert(start == 0 && amount == len && stride == sizeof(vv_owner));
    assert(live[index_of((void *)data)].bytes == (n+2)*stride);
    const vv_owner *cells = data;
    if (!snapshots) { assert(len == n); backing = cells; }
    else { assert(snapshots == 1 && backing == cells); kept = len; }
    unsigned previous = 0;
    for (size_t i = 0; i < len; ++i) {
        struct block payload = live[index_of(cells[i].data)];
        assert(payload.client && cells[i].len == 2 && cells[i].data[1] == (cells[i].data[0]^90));
        if (!snapshots) assert(payload.attempt == i+1);
        else { assert(previous < payload.attempt); survivors[i] = payload.attempt; }
        previous = payload.attempt;
    }
    ++snapshots;
    return vv_slice_open(out,data,len,start,amount,stride);
}

#ifndef PRISTINE
static void predicate_site(const vv_owner *v) {
    assert(snapshots == 1 && probes < n && v == backing+probes);
    assert(live[index_of(v->data)].attempt == probes+1);
    earlier_drops[probes++] = n_events;
}
#endif

#define vv_slice_open snapshot
#include "unit.c"

int main(void) {
    uint64_t shape,limit,mode;
    int deny;
    while (scanf("%"SCNu64" %"SCNu64" %"SCNu64" %"SCNu64" %d", &n,&shape,&limit,&mode,&deny)==5) {
        trace_begin(deny);
        snapshots=probes=kept=0;
        uint64_t h=0;
        bool ok=vive_retain(n,shape,limit,mode,&h);
        assert(snapshots == (ok ? 2u : 0u));
        for (unsigned i=0; i<probes; ++i) printf("%s%u",i?",":"",earlier_drops[i]);
        putchar('|');
        for (unsigned i=0; i<kept; ++i) printf("%s%u",i?",":"",survivors[i]);
        putchar('|');
        trace_print(ok,h);
    }
}
