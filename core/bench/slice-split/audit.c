#include "../owned-vector/owner_trace.h"
#include "vive_core.h"

static uint64_t first, amount, probes[64];
static struct span { uint64_t first, length; } chunks[64];
static unsigned opened, n_probes, n_chunks, at_open;
static const vv_owner *base;
static const uint64_t *payload[64];

#ifndef PRISTINE
static bool original_slice(vv_slice *out, const void *data, size_t n,
                           uint64_t offset, uint64_t length, size_t stride) {
    bool ok = vv_slice_open(out, data, n, offset, length, stride);
    assert(stride == sizeof(vv_owner));
    if (!opened++) {
        assert(offset == first && length == amount && n < 64);
        if (ok) {
            base = out->data;
            at_open = attempts;
            for (size_t i = 0; i < length; ++i) {
                vv_owner x = base[i];
                assert(x.len == 2 && x.data[0] == first+i && x.data[1] == (x.data[0]^90));
                assert(live[index_of(x.data)].client);
                payload[i] = x.data;
            }
        }
    } else {
        assert(ok && data == base && n == amount && attempts == at_open);
        assert(out->len == length && out->data == (length ? base+offset : NULL));
        assert(n_chunks < 64);
        chunks[n_chunks++] = (struct span){first+offset, length};
        for (size_t i = 0; i < length; ++i)
            assert(((const vv_owner *)out->data)[i].data == payload[offset+i]);
    }
    return ok;
}

static void observed_predicate(const vv_owner *x) {
    uint64_t id = x->data[0];
    assert(id >= first && id-first < amount && x == &base[id-first]);
    assert(x->data == payload[id-first] && x->len == 2 && x->data[1] == (id^90));
    assert(n_probes < 64 && attempts == at_open);
    probes[n_probes++] = id;
}

#define vv_slice_open original_slice
#endif
#include "unit.c"

int main(void) {
    uint64_t n, kind, limit, walk, pred, stop;
    int denial;
    while (scanf("%" SCNu64 " %" SCNu64 " %" SCNu64 " %" SCNu64 " %" SCNu64 " %" SCNu64
                 " %" SCNu64 " %" SCNu64 " %d", &n,&first,&amount,&kind,&limit,&walk,&pred,&stop,&denial) == 9) {
        trace_begin(denial);
        opened = n_probes = n_chunks = 0;
        uint64_t h = 0;
        bool ok = vive_split(n, first, amount, kind, limit, walk, pred, stop, &h);
        trace_print(ok, h);
        for (size_t i = 0; i < n_probes; ++i) printf("%s%" PRIu64, i ? " " : "", probes[i]);
        puts("");
        for (size_t i = 0; i < n_chunks; ++i)
            printf("%s%" PRIu64 ",%" PRIu64, i ? " " : "", chunks[i].first, chunks[i].length);
        puts("");
    }
}
