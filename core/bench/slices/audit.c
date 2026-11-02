#include "../owned-vector/owner_trace.h"
#include "vive_core.h"

/* Inspect the descriptors produced by compiled slice opens, including
   nested windows. Every nonempty view must point into the original vector. */
static unsigned opens, nonempty;
static bool checked_open(vv_slice *out, const void *data, size_t len,
                         uint64_t start, uint64_t length, size_t stride) {
    ++opens;
    bool ok = vv_slice_open(out, data, len, start, length, stride);
    if (ok && length) {
        ++nonempty;
        uintptr_t begin = (uintptr_t)out->data, size = length * stride;
        bool original = false;
        for (unsigned i = 0; i < count; ++i) {
            uintptr_t base = (uintptr_t)live[i].ptr;
            if (!live[i].client && begin >= base && begin - base < live[i].bytes &&
                size <= live[i].bytes - (begin - base))
                original = true;
        }
        assert(original && out->len == length && begin == (uintptr_t)data + start*stride);
    } else if (ok) {
        assert(!out->len);
    }
    return ok;
}
#define vv_slice_open checked_open
#include "unit.c"

int main(void) {
    uint64_t a, b, c, d, e, f, digest;
    int denied;
    while (scanf("%" SCNu64 "%" SCNu64 "%" SCNu64 "%" SCNu64 "%" SCNu64 "%" SCNu64 "%d",
                 &a,&b,&c,&d,&e,&f,&denied) == 7) {
        digest = 0;
        trace_begin(denied);
#if TRACE_ENTRY == 0
        bool ok = vive_entry(a,b,c,d,e,f,&digest);
#elif TRACE_ENTRY == 1
        bool ok = vive_entry(a,b,c,d,&digest);
#else
        bool ok = vive_entry(a,&digest);
#endif
        trace_print(ok,digest);
    }
    assert(opens && nonempty);
}
