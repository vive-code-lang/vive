#define VIVE_OWNER_TRACE_CAPACITY 32
#include "../owned-vector/owner_trace.h"
#include "unit.c"

int main(void) {
    uint64_t normal[]={(1*257+111)*257+11,2*257+11,1*257+11};
    for(unsigned mode=0;mode<3;++mode){
        unsigned limit=0;
        for(int deny=-1;deny<(int)limit;++deny){
            trace_begin(deny);
            uint64_t result=UINT64_MAX;
            bool ok=vive_ticket_within(mode,&result);
            assert(!count);
            if(deny<0){
                limit=attempts;
                assert(ok && result==normal[mode]);
                assert(n_events==(mode==0?3:mode==1?1:2));
                assert(events[n_events-1].head==11);
                if(mode!=1)assert(events[0].head==880);
                if(mode==0)assert(events[1].head==111);
            }else{
                assert(ok==(deny!=0));
                for(unsigned i=0;i<n_events;++i){
                    assert(events[i].head==11 || events[i].head==111 || events[i].head==880);
                    assert(events[i].attempt!=(unsigned)deny);
                    for(unsigned j=0;j<i;++j)assert(events[i].attempt!=events[j].attempt);
                }
            }
            printf("%u %d %d %"PRIu64" %u %u\n",mode,deny,ok,result,attempts,n_events);
        }
    }
}
