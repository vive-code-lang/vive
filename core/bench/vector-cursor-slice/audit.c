#include "../owned-vector/owner_trace.h"
#include "vive_core.h"

struct member { uint64_t tag; vv_owner data; };
static uint64_t nonempty, empty, refused, payloads, no_backing, with_holes;

static bool inspect_slice(vv_slice *out, const vv_compact *c, uint64_t start,
                          uint64_t length, size_t stride) {
    vv_compact before = *c;
    unsigned calls = attempts, drops = n_events, blocks = count;
    assert(c->kept <= c->read && c->read <= c->storage.len);
    size_t unread = c->storage.len - c->read;
    bool valid = start <= unread && length <= unread - start;
    bool ok = vv_compact_slice_open(out, c, start, length, stride);
    assert(ok == valid && calls == attempts && drops == n_events && blocks == count);
    assert(c->kept == before.kept && c->read == before.read &&
           c->storage.data == before.storage.data && c->storage.len == before.storage.len &&
           c->storage.cap == before.storage.cap);
    if (!ok) {
        ++refused;
        return false;
    }
    assert(out->len == length && stride == sizeof(struct member));
    if (!length) {
        assert(out->data == NULL);
        ++empty;
        no_backing += c->storage.data == NULL;
        return true;
    }

    const unsigned char *base = c->storage.data;
    assert(!live[index_of(c->storage.data)].client);
    assert(out->data == base + (c->read + start) * stride);
    ++nonempty;
    with_holes += c->read > c->kept;
    for (size_t i = 0; i < length; ++i) {
        struct member x;
        memcpy(&x, out->data + i * stride, sizeof(x));
        assert(x.data.len == 2 && x.data.data[0] == x.tag && x.data.data[1] == (x.tag ^ 90));
        assert(live[index_of(x.data.data)].attempt == x.tag + 1);
        ++payloads;
    }
    return true;
}

/* A whole loan builds a descriptor directly. Compare the descriptor passed
   to scan with a checked projection of the cursor used to compute its length. */
static const vv_compact *parent;

static size_t remember(const vv_compact *c) {
    parent = c;
    return vv_compact_unread(c);
}

static bool inspect_child(vv_slice *out, const void *data, size_t len,
                          uint64_t start, uint64_t length, size_t stride) {
    if (parent) {
        vv_slice expected;
        bool ok = inspect_slice(&expected, parent, 0, vv_compact_unread(parent), stride);
        assert(ok && data == expected.data && len == expected.len);
        parent = NULL;
    }
    return vv_slice_open(out, data, len, start, length, stride);
}

#define vv_compact_unread remember
#define vv_slice_open inspect_child
#define vv_compact_slice_open inspect_slice
#include "unit.c"

int main(int argc, char **argv) {
    bool summary = argc == 2 && strcmp(argv[1], "--summary") == 0;
    uint64_t n, a, b, c;
    int denied;
    while (scanf("%" SCNu64 " %" SCNu64 " %" SCNu64 " %" SCNu64 " %d",
                 &n, &a, &b, &c, &denied) == 5) {
        trace_begin(denied);
        parent = NULL;
        uint64_t h = 0;
        bool ok = vive_shift(n, a, b, c, &h);
        assert(count == 0);
        if (!summary) trace_print(ok,h);
    }
    if (summary) printf("%" PRIu64 " %" PRIu64 " %" PRIu64 " %" PRIu64 " %" PRIu64 " %" PRIu64 "\n",
                        nonempty, empty, refused, payloads, no_backing, with_holes);
}
