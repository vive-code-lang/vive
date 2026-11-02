#include "../owned-vector/owner_trace.h"
#include "vive_core.h"

static uint64_t n, k, offset, shape, mode, op;
static const vv_owner *original;
static const uint64_t *payloads[64];
static unsigned opens, query_calls, actual_views, identity_reads, aliased;
static bool began_query;

static bool inspect(vv_slice *out, const void *data, size_t len,
                    uint64_t start, uint64_t amount, size_t stride) {
    unsigned before = attempts, drops = n_events;
    bool ok = vv_slice_open(out, data, len, start, amount, stride);
    assert(before == attempts && drops == n_events && stride == sizeof(vv_owner));
    if (ok) {
        assert(start <= len && amount <= len-start && out->len == amount);
        assert(out->data == (amount ? (const vv_owner *)data + start : NULL));
    } else {
        assert(start > len || amount > len-start);
    }
    if (!opens) {
        assert(ok && start == 0 && len == n && amount == n && n < 64);
        original = data;
        for (size_t i = 0; i < n; ++i) {
            vv_owner v = original[i];
            assert(v.len == 2 && live[index_of(v.data)].client && v.data[1] == (v.data[0] ^ 90));
            payloads[i] = v.data;
        }
    } else if (opens == 1) {
        if (mode == 3) {
            assert(data == original && start == offset && amount == k);
            aliased += ok && amount > 0;
        } else {
            assert(ok && start == 0 && amount == k && (n == 0 || k == 0 || data != original));
        }
        began_query = ok;
        query_calls = attempts;
    } else {
        assert(op == 3 || op == 4);
        assert(ok && data == original && start == (op == 3 ? k : 0) && amount == n-k);
        assert(attempts == query_calls);
        ++actual_views;
        const vv_owner *residents = out->data;
        for (size_t i = 0; i < amount; ++i) {
            assert(residents[i].data == payloads[start+i]);
            ++identity_reads;
        }
    }
    ++opens;
    return ok;
}
#define vv_slice_open inspect
#include "unit.c"

int main(int argc, char **argv) {
    bool summary = argc == 2 && !strcmp(argv[1], "--summary");
    int denied;
    while (scanf("%" SCNu64 "%" SCNu64 "%" SCNu64 "%" SCNu64 "%" SCNu64 "%" SCNu64 "%d",
                 &n,&k,&offset,&shape,&mode,&op,&denied) == 7) {
        uint64_t h = 0;
        opens = 0;
        began_query = false;
        trace_begin(denied);
        bool ok = vive_match(n,k,offset,shape,mode,op,&h);
        if (began_query) assert(attempts == query_calls);
        if (summary) assert(count == 0);
        else trace_print(ok,h);
    }
    if (summary) printf("%u %u %u\n", actual_views, identity_reads, aliased);
}
