#include "../heap-storage/observer.h"

static const void *backing;
static uint64_t n, phase, retained, originals;

static void observe_heap(const vv_owner *cells, size_t len, size_t capacity) {
    assert(capacity == n + 2);
    if (!phase) {
        backing=cells;
        assert(len == n);
    } else {
        assert(cells == backing && len == phase-1);
        ++retained;
    }
    for (size_t i=0; i<len; ++i) {
        const vv_owner *v=&cells[i];
        assert(v->len==2 && v->data[1]==(v->data[0]^90));
        assert(live[index_of(v->data)].client);
        ++originals;
    }
    ++phase;
}

#include "unit.c"

int main(int argc, char **argv) {
    bool summary = argc==2 && !strcmp(argv[1],"--summary");
    uint64_t shape,limit,mode;
    int denied;
    while (scanf("%" SCNu64 " %" SCNu64 " %" SCNu64 " %" SCNu64 " %d",
                 &n,&shape,&limit,&mode,&denied)==5) {
        trace_begin(denied);
        phase=0;
        uint64_t h=0;
        bool ok=vive_drain(n,shape,limit,mode,&h);
        assert(!count && (!ok || phase==3));
        if (!summary) trace_print(ok,h);
    }
    if (summary) printf("%" PRIu64 " %" PRIu64 "\n",retained,originals);
}
