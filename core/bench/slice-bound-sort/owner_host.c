#define VIVE_OWNER_TRACE_CAPACITY 2048
#include "../owned-vector/owner_trace.h"
static unsigned begin, parked, phase, original[trace_capacity];
#ifdef STABLE
static int deny_scratch=-1;
#endif
static void release_at_end(void *p) {
    if (p && live[index_of(p)].client) assert(phase==2);
    release(p);
}
#undef VV_FREE
#define VV_FREE release_at_end
#include "unit.c"

bool sort_owner_phase(uint64_t point) {
    phase=(unsigned)point;
    if(point==1) {
        begin=attempts;parked=0;
#ifdef STABLE
        if(deny_scratch>=0) deny=begin+(unsigned)deny_scratch;
#endif
        for(unsigned i=0;i<count;++i) if(live[i].client) {
            uint64_t id=((uint64_t *)live[i].ptr)[0];
            assert(id>0 && id<trace_capacity);
            original[id]=live[i].attempt;++parked;
        }
    } else {
#ifdef STABLE
        assert(attempts-begin<=2);
        deny=UINT32_MAX;
#else
        assert(begin==attempts);
#endif
    }
    return true;
}
int main(int argc, char **argv) {
#ifdef STABLE
    if(argc==2) deny_scratch=atoi(argv[1]);
#endif
    uint64_t n,cut,half,shape,rev,block,h;
    while(scanf("%" SCNu64 " %" SCNu64 " %" SCNu64 " %" SCNu64 " %" SCNu64 " %" SCNu64,&n,&cut,&half,&shape,&rev,&block)==6) {
        trace_begin(-1);phase=0;parked=0;
#if defined(NATURAL_ORDER)
        assert(vive_natural(n,cut,half,shape,rev,block,&h));
#elif defined(SELECT_NTH)
        uint64_t rank;
        assert(scanf("%" SCNu64,&rank)==1);
        assert(vive_owned_select(n,cut,half,shape,rev,block,rank,&h));
#else
        assert(vive_owned_sort(n,cut,half,shape,rev,block,&h));
#endif
        assert(phase==2 && !count && parked==n && n_events==n);
        printf("%" PRIu64 " %u",h,attempts-begin);
#ifdef STABLE
        if (deny_scratch >= 0) printf(" %u", begin + (unsigned)deny_scratch);
#endif
        for(unsigned i=0;i<n_events;++i) {
            assert(original[events[i].head]==events[i].attempt);
            printf(" %u:%" PRIu64,events[i].attempt,events[i].head);
        }
        putchar('\n');
    }
}
