#include "../owned-vector/owner_trace.h"
#include "vive_core.h"

static const void *backing;
static uint64_t n, phase, retained, originals;

static bool inspect(vv_slice *out, const void *data, size_t len, uint64_t start,
                    uint64_t amount, size_t stride) {
    assert(start == 0 && len == amount && stride == sizeof(vv_owner));
    assert(vv_slice_open(out,data,len,start,amount,stride));
    assert(out->len == len && out->data == (len ? data : NULL));
    assert(live[index_of((void *)data)].bytes == (n+2)*stride);
    if (!phase) {
        backing=data;
        assert(len == n);
    } else {
        assert(data == backing && len == phase-1);
        ++retained;
    }
    const vv_owner *cells=data;
    for (size_t i=0; i<len; ++i) {
        const vv_owner *v=&cells[i];
        assert(v->len==2 && v->data[1]==(v->data[0]^90));
        assert(live[index_of(v->data)].client);
        ++originals;
    }
    ++phase;
    return true;
}

#define vv_slice_open inspect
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
