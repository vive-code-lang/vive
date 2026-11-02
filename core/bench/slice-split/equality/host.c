#include "../../owned-vector/owner_trace.h"
#include "vive_core.h"

static uint64_t n, first, amount, key, shape;
#ifndef PRISTINE
static const vv_owner *base;
static const uint64_t *payload[trace_capacity], *needle_data;
static unsigned opened, n_probes, n_parts, probes[trace_capacity];
static struct part { uint64_t start, length; } parts[trace_capacity];

static bool original_slice(vv_slice *out, const void *data, size_t count, uint64_t offset,
                           uint64_t length, size_t stride) {
    assert(stride == sizeof(vv_owner) && count < trace_capacity);
    bool ok = vv_slice_open(out, data, count, offset, length, stride);
    if (opened++ == 0) {
        assert(count == n && offset == first && length == amount);
        if (ok) {
            base = out->data;
            for (size_t i = 0; i < length; ++i) {
                const vv_owner *x = base + i;
                assert(x->len == 2 && live[index_of(x->data)].attempt == first + i + 1);
                assert(x->data[1] == (x->data[0] ^ 90));
                payload[i] = x->data;
            }
        }
    } else {
        assert(ok && data == base && count == amount && attempts == n + 2);
        assert(out->data == (length ? base + offset : NULL));
        assert(n_parts < trace_capacity);
        parts[n_parts++] = (struct part){first + offset, length};
        for (size_t i = 0; i < length; ++i)
            assert(((const vv_owner *)out->data)[i].data == payload[offset + i]);
    }
    return ok;
}

static bool original_window(vv_slice *out, const void *data, size_t count, uint64_t offset,
                            uint64_t length, size_t stride) {
    assert(opened && data == base && count == amount && stride == sizeof(vv_owner));
    assert(attempts == n + 2);
    bool ok = vv_slice_open(out, data, count, offset, length, stride);
    assert(ok && out->len == length && out->data == (length ? base + offset : NULL));
    for (size_t i = 0; i < length; ++i)
        assert(((const vv_owner *)out->data)[i].data == payload[offset + i]);
    return ok;
}

static void observe_equal(const vv_owner *x, const vv_owner *needle) {
    struct block b = live[index_of(x->data)], k = live[index_of(needle->data)];
    assert(b.client && k.client && k.attempt == n + 1 && needle->len == 2);
    assert(needle->data[0] == key && needle->data[1] == (key ^ 90));
    if (!needle_data) needle_data = needle->data;
    assert(needle->data == needle_data && attempts == n + 2);
    unsigned index = b.attempt - 1;
    assert(index >= first && index - first < amount);
    assert(x == base + (index - first) && x->data == payload[index - first]);
    assert(n_probes < trace_capacity);
    probes[n_probes++] = index;
}
#define vv_slice_open original_slice
#endif
#include "unit.c"

int main(void) {
    uint64_t kind, limit, order, stop;
    int denied;
    while (scanf("%"SCNu64" %"SCNu64" %"SCNu64" %"SCNu64" %"SCNu64" %"SCNu64
                 " %"SCNu64" %"SCNu64" %"SCNu64" %d", &n,&first,&amount,&key,&shape,
                 &kind,&limit,&order,&stop,&denied) == 10) {
        trace_begin(denied);
#ifndef PRISTINE
        opened = n_probes = n_parts = 0;
        needle_data = NULL;
#endif
        uint64_t h = 0;
        bool ok = vive_equal(n,first,amount,key,shape,kind,limit,order,stop,&h);
        trace_print(ok, h);
#ifndef PRISTINE
        for (unsigned i=0; i<n_probes; ++i) printf("%s%u",i?" ":"",probes[i]);
#endif
        putchar('|');
#ifndef PRISTINE
        for (unsigned i=0; i<n_parts; ++i)
            printf("%s%"PRIu64",%"PRIu64,i?" ":"",parts[i].start,parts[i].length);
#endif
        putchar('\n');
    }
}
