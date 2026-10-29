#include "../owned-vector/owner_trace.h"
#include "unit.c"

enum { max_words = 24 };

int main(void) {
    uint64_t mode, shape, n, first, rows, gap, fail;
    int denial;
    while (scanf("%"SCNu64" %"SCNu64" %"SCNu64" %"SCNu64" %"SCNu64" %"SCNu64" %"SCNu64" %d",
                 &mode,&shape,&n,&first,&rows,&gap,&fail,&denial)==8) {
        uint64_t image[max_words+2], result=UINT64_MAX;
        memset(image,0xff,sizeof image);
        trace_begin(denial);
        bool ok=vive_held((uint8_t *)(image+1),max_words*sizeof(uint64_t),
                          mode,shape,n,first,rows,gap,fail,&result);
        assert(!count && image[0]==UINT64_MAX && image[max_words+1]==UINT64_MAX);
        unsigned length=ok?(unsigned)(result>>32):0;
        assert(length<=max_words && (ok || result==UINT64_MAX));
        for(unsigned i=length;i<max_words;++i) assert(image[i+1]==UINT64_MAX);
        printf("%u %u",attempts,ok);
        if(ok) {
            printf(" %"PRIu64,result);
            for(unsigned i=0;i<length;++i) printf(" %"PRIu64,image[i+1]);
        }
        printf(" |");
        for(unsigned i=0;i<n_events;++i) printf(" %u:%"PRIu64,events[i].attempt,events[i].head);
        putchar('\n');
    }
}
