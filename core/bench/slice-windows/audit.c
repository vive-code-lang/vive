#include "../owned-vector/owner_trace.h"
#include "vive_core.h"

static uint64_t n, first, length, width, bits;
static const vv_owner *base;
static uint64_t lo, hi;
static unsigned opens, windows, addresses;

static bool inspect(vv_slice *out, const void *data, size_t len, uint64_t at,
                    uint64_t size, size_t stride) {
    bool ok=vv_slice_open(out,data,len,at,size,stride);
    assert(stride==sizeof(vv_owner));
    if (opens++ == 0) {
        assert(data || n==0);
        assert(len==n && at==first && size==length);
        assert(ok==(first<=n && length<=n-first));
        if (ok) {
            base=out->data;
            lo=0; hi=width && width<=length ? length-width+1 : 0;
            assert(base==(length ? (const vv_owner *)data+first : NULL));
        }
    } else {
        assert(ok && data==base && size==width && lo<hi);
        bool back = opens==2 ? false : opens==3 ? true : (bits&1);
        if (opens>3) bits>>=1;
        uint64_t i=back ? --hi : lo++;
        assert(at==i && out->data==base+i);
        ++windows;
        const vv_owner *items=out->data;
        for (size_t j=0; j<width; ++j) {
            assert(items[j].data==base[i+j].data && items[j].len==2);
            assert(live[index_of(items[j].data)].client);
            assert(items[j].data[0]==first+i+j && items[j].data[1]==((first+i+j)^90));
            ++addresses;
        }
    }
    return ok;
}
#define vv_slice_open inspect
#include "unit.c"

int main(int argc,char **argv) {
    bool summary=argc==2 && !strcmp(argv[1],"--summary");
    uint64_t pattern;
    int denied;
    while (scanf("%" SCNu64 "%" SCNu64 "%" SCNu64 "%" SCNu64 "%" SCNu64 "%d",
                 &n,&first,&length,&width,&pattern,&denied)==6) {
        uint64_t h=0;
        trace_begin(denied); opens=0; bits=pattern;
        bool ok=vive_window_trace(n,first,length,width,pattern,&h);
        if (summary) assert(!count);
        else trace_print(ok,h);
    }
    if (summary) printf("%u %u\n",windows,addresses);
}
