#include "../owned-vector/owner_trace.h"
static void *salt;
static unsigned phase,start,op_attempts,opened,freed[trace_capacity],salt_dropped;
static uint64_t seed;
static int relative_deny;

static void *client_alloc(size_t n) {
    unsigned id=attempts;
    void *p=fresh(n,id!=0,false);
    if (id==0) { assert(n==16 && p); salt=p; }
    return p;
}
static void client_free(void *p) {
    if (p) {
        unsigned id=live[index_of(p)].attempt;
        freed[id]=phase;
        if (id==0) {
            const uint64_t *w=p;
            assert(p==salt && phase==4 && w[0]==seed && w[1]==UINT64_C(1099511628211));
            assert(!salt_dropped);salt_dropped=1;
        }
    }
    release(p);
}
#undef VV_MALLOC
#undef VV_FREE
#define VV_MALLOC(n) client_alloc(n)
#define VV_FREE client_free
#include "owner_unit.c"

bool bound_marker(uint64_t section,uint64_t state) {
    phase=(unsigned)section;
    if (phase==1) {
        start=attempts;
        if (relative_deny>=0) deny=start+(unsigned)relative_deny;
    } else if (phase==2) {
        op_attempts=attempts-start;opened=(unsigned)state;deny=UINT32_MAX;
    }
    return true;
}
int main(void) {
    uint64_t mode,h;
    while(scanf("%" SCNu64 " %" SCNu64 " %d",&seed,&mode,&relative_deny)==3) {
        trace_begin(-1);phase=0;salt_dropped=0;opened=2;
        assert(vive_owners(seed,mode,&h));assert(!count && opened<2 && salt_dropped);
        printf("%u %u %u %" PRIu64,opened,start,op_attempts,h);
        for(unsigned i=0;i<n_events;i++) {
            unsigned id=events[i].attempt;
            printf(" %u:%" PRIu64 ":%u",id,events[i].head,freed[id]);
        }
        putchar('\n');
    }
}
