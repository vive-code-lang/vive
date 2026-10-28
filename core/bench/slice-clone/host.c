#include <inttypes.h>
#include <stdio.h>
#ifdef AUDIT
#define VIVE_OWNER_TRACE_CAPACITY 256
#include "../owned-vector/owner_trace.h"
#endif
#ifdef OBSERVE_CLONES
#include "observed.c"
#else
#include "unit.c"
#endif
int main(void) {
    uint64_t a[8],result;
    int denied;
    while(1) {
#ifdef WORDS
        if(scanf("%"SCNu64" %"SCNu64" %"SCNu64" %"SCNu64" %"SCNu64" %d",&a[0],&a[1],&a[2],&a[3],&a[4],&denied)!=6)break;
#else
        if(scanf("%"SCNu64" %"SCNu64" %"SCNu64" %"SCNu64" %"SCNu64" %"SCNu64" %"SCNu64" %"SCNu64" %d",
                 &a[0],&a[1],&a[2],&a[3],&a[4],&a[5],&a[6],&a[7],&denied)!=9)break;
#endif
#ifdef AUDIT
        trace_begin(denied);
#endif
#ifdef OBSERVE_CLONES
        reset_observer();
#endif
        result=0;
#ifdef WORDS
        bool ok=vive_words(a[0],a[1],a[2],a[3],a[4],&result);
#else
        bool ok=vive_owners(a[0],a[1],a[2],a[3],a[4],a[5],a[6],a[7],&result);
#endif
#ifdef OBSERVE_CLONES
        printf("%zu %zu %zu %zu %zu|",opens,visits,completed_clones,cancels,closes);
#endif
#ifdef AUDIT
        trace_print(ok,result);
#else
        printf("%u %"PRIu64"\n",ok,result);
#endif
    }
}
