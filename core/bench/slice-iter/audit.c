#include "../owned-vector/owner_trace.h"
#include "vive_core.h"

struct interval { size_t offset,len; };
static struct interval intervals[96];
static uint64_t ids[96],n,first,amount;
static size_t nranges,nids,opens,reads,returned;
static const vv_owner *source;

static bool opening(vv_slice *out,const void *storage,size_t len,uint64_t offset,uint64_t size,size_t stride) {
    bool ok=vv_slice_open(out,storage,len,offset,size,stride);
    assert(stride==sizeof(vv_owner));
    if (!opens++) {
        assert(len==n && offset==first && size==amount && ok==(first<=n && amount<=n-first));
        if (ok) source=out->data;
    } else {
        assert(ok && storage==source && len==amount && offset<=amount && size<=amount-offset);
        assert(out->len==size && out->data==(size?source+offset:NULL));
        assert(nranges<96);
        intervals[nranges++]=(struct interval){offset,size};
        ++returned;
    }
    return ok;
}

/* Called only at the checked read_borrow worker's entry. The returned
   reference points into the original buffer, including the clone's held item. */
static void observe_returned(const vv_owner *item) {
    assert(item && item->len==2 && live[index_of(item->data)].client);
    uint64_t id=item->data[0];
    assert(id>=first && id-first<amount && item==source+(id-first));
    assert(item->data[1]==(id^90) && nids<96);
    ids[nids++]=id;
    ++reads;
}
#define vv_slice_open opening
#include "unit.c"

int main(int argc,char **argv) {
    bool summary=argc==2 && !strcmp(argv[1],"--summary");
    int denied;uint64_t skip,mode;
    while (scanf("%" SCNu64 " %" SCNu64 " %" SCNu64 " %" SCNu64 " %" SCNu64 " %d",
                 &n,&first,&amount,&skip,&mode,&denied)==6) {
        uint64_t h=0;
        trace_begin(denied);
        opens=nranges=nids=0;
        bool ok=vive_iter(n,first,amount,skip,mode,&h);
        assert(!count);
        if (summary) continue;
        trace_print(ok,h);
        for (size_t i=0;i<nranges;++i) {
            if (i) putchar(' ');
            if (intervals[i].len) printf("%zu,%zu",intervals[i].offset,intervals[i].len);
            else printf("-,0");
        }
        putchar('|');
        for (size_t i=0;i<nids;++i) printf("%s%" PRIu64,i?" ":"",ids[i]);
        putchar('\n');
    }
    if (summary) printf("%zu %zu\n",returned,reads);
}
