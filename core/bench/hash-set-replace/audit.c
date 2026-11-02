#include "../owned-vector/owner_trace.h"
#include "vive_core.h"

/* Every slot transition names the actual payload's first allocation, including
   two allocations with equal contents and distinct identities. */
struct transition { char op; size_t slot; unsigned attempt; };
static struct transition transitions[4*trace_capacity];
static size_t changes;

static void note(char op, vv_slots *s, size_t i) {
    vv_owner resident=((vv_owner *)s->data)[i];
    struct block allocation=live[index_of(resident.data)];
    assert(resident.len==2 && allocation.client && allocation.bytes==16);
    assert(changes<sizeof transitions/sizeof *transitions);
    transitions[changes++]=(struct transition){op,i,allocation.attempt};
}

static void occupied(vv_slots *s,size_t i) {
    note('+',s,i);
    vv_slots_occupy(s,i);
}

static void vacated(vv_slots *s,size_t i) {
    note('-',s,i);
    vv_slots_vacate(s,i);
}

#define vv_slots_occupy occupied
#define vv_slots_vacate vacated
#include "unit.c"

int main(void) {
    uint64_t n,reserve,hole,base,stride,rounds;
    int denied;
    while (scanf("%" SCNu64 " %" SCNu64 " %" SCNu64 " %" SCNu64
                 " %" SCNu64 " %" SCNu64 " %d",&n,&reserve,&hole,&base,&stride,&rounds,&denied)==7) {
        uint64_t h=0;
        changes=0;
        trace_begin(denied);
        bool ok=vive_set_replace(n,reserve,hole,base,stride,rounds,&h);
        trace_print(ok,h);
        for (size_t i=0;i<changes;++i)
            printf("%s%c%zu,%u",i?" ":"",transitions[i].op,transitions[i].slot,transitions[i].attempt);
        putchar('\n');
    }
}
