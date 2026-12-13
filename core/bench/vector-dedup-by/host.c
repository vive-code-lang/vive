#include "../owned-vector/owner_trace.h"
#include "vive_core.h"

static uint64_t n;
static unsigned snapshots, visits, kept;
static const vv_owner *backing;
static unsigned ids[trace_capacity], survivors[trace_capacity];
static uint64_t tags[trace_capacity];

static struct block original(const vv_owner *x) {
    struct block b = live[index_of(x->data)];
    assert(b.client && b.bytes == 16 && x->len == 2 && x->data[1] == (x->data[0]^90));
    return b;
}

static bool snapshot(vv_slice *out, const void *data, size_t length, uint64_t start,
                     uint64_t amount, size_t stride) {
    assert(start == 0 && amount == length && stride == sizeof(vv_owner));
    const vv_owner *cells = data;
    if (!snapshots && !length) {
        /* The empty shared view omits the vector's reserved backing. */
        assert(!data && count == 1);
        cells = live[0].ptr;
    }
    struct block b = live[index_of((void *)cells)];
    assert(!b.client && b.attempt == 0 && b.bytes == (n+2)*stride);
    if (!snapshots) {
        assert(length == n);
        backing = cells;
        for (size_t i=0; i<length; ++i) assert(original(cells+i).attempt == i+1);
    } else {
        assert(snapshots == 1 && cells == backing);
        kept = length;
        for (size_t i=0; i<length; ++i) survivors[i] = original(cells+i).attempt;
    }
    ++snapshots;
    return vv_slice_open(out,data,length,start,amount,stride);
}

#ifndef PRISTINE
static void record_touch(const vv_owner *x) {
    assert(snapshots == 1 && visits < trace_capacity);
    ids[visits] = original(x).attempt;
    tags[visits++] = x->data[0];
}
#endif
#define vv_slice_open snapshot
#include "unit.c"

int main(void) {
    uint64_t shape, method, rule, stop;
    int denied;
    while (scanf("%"SCNu64" %"SCNu64" %"SCNu64" %"SCNu64" %"SCNu64" %d",
                 &n,&shape,&method,&rule,&stop,&denied)==6) {
        trace_begin(denied);
        snapshots=visits=kept=0;
        uint64_t h=0;
        bool ok=vive_dedup(n,shape,method,rule,stop,&h);
        assert(snapshots == (ok ? 2u : 0u));
        for (unsigned i=0; i<visits; ++i) printf("%s%u,%"PRIu64,i?" ":"",ids[i],tags[i]);
        putchar('|');
        for (unsigned i=0; i<kept; ++i) printf("%s%u",i?" ":"",survivors[i]);
        putchar('|');
        trace_print(ok,h);
    }
}
