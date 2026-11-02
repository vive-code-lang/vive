#include "../owned-vector/owner_trace.h"
#include "vive_core.h"

struct region { size_t first, size; };
static struct region regions[128];
static size_t regions_n;
static unsigned addresses, returned;
static uint64_t n,first,length;
static unsigned opens;
static const vv_owner *source;

static bool inspect(vv_slice *out,const void *data,size_t len,uint64_t start,uint64_t size,size_t stride) {
    bool ok=vv_slice_open(out,data,len,start,size,stride);
    assert(stride==sizeof(vv_owner));
    if (opens++==0) {
        assert(len==n && start==first && size==length);
        assert(ok==(first<=n && length<=n-first));
        if (ok) source=out->data;
    } else {
        assert(ok && data==source && len==length);
        assert(start<=len && size<=len-start && out->len==size);
        assert(out->data==(size ? source+start : NULL));
        assert(regions_n<sizeof regions/sizeof *regions);
        regions[regions_n++]=(struct region){start,size};
        const vv_owner *items=out->data;
        for (size_t j=0;j<size;++j) {
            const vv_owner value=items[j];
            assert(value.data==source[start+j].data && live[index_of(value.data)].client);
            assert(value.len==2 && value.data[0]==first+start+j && value.data[1]==(value.data[0]^90));
            ++addresses;
        }
        ++returned;
    }
    return ok;
}

#define vv_slice_open inspect
#include "unit.c"

int main(int argc,char **argv) {
    bool summary=argc==2 && !strcmp(argv[1],"--summary");
    uint64_t width,kind,pattern;
    int denied;
    while (scanf("%" SCNu64 " %" SCNu64 " %" SCNu64 " %" SCNu64 " %" SCNu64 " %" SCNu64 " %d",
                 &n,&first,&length,&width,&kind,&pattern,&denied)==7) {
        uint64_t h=0;
        opens=0;
        regions_n=0;
        trace_begin(denied);
        bool ok=vive_chunks(n,first,length,width,kind,pattern,&h);
        assert(!count);
        if (summary) continue;
        trace_print(ok,h);
        for (size_t i=0;i<regions_n;++i) {
            if (i) putchar(' ');
            if (regions[i].size) printf("%zu,%zu",regions[i].first,regions[i].size);
            else fputs("-,0",stdout);
        }
        putchar('\n');
    }
    if (summary) printf("%u %u\n",returned,addresses);
}
